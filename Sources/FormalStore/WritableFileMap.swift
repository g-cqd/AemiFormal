#if canImport(Darwin)
    internal import Darwin
#elseif canImport(Glibc)
    internal import Glibc
#endif

/// Growable `PROT_READ | PROT_WRITE` `MAP_SHARED` file mapping for disk-backed state sets,
/// trace logs, and checkpoints (Roadmap 0041).
@safe public final class WritableFileMap {
    public let path: String
    private var fd: Int32
    private var base: UnsafeMutableRawPointer?
    public private(set) var capacity: Int

    /// Opens or creates `path` and maps `initialSize` bytes read-write.
    public init(path: String, initialSize: Int = 4096) throws(FormalStoreError) {
        let size = max(4096, initialSize)
        let opened = unsafe open(path, O_RDWR | O_CREAT, S_IRUSR | S_IWUSR)
        guard opened >= 0 else {
            throw .ioError("open(\(path)) failed with errno \(errno)")
        }
        var st = stat()
        guard unsafe fstat(opened, &st) == 0 else {
            close(opened)
            throw .ioError("fstat(\(path)) failed with errno \(errno)")
        }
        let targetSize = max(size, Int(st.st_size))
        if Int(st.st_size) < targetSize {
            guard ftruncate(opened, off_t(targetSize)) == 0 else {
                close(opened)
                throw .ioError("ftruncate(\(path), \(targetSize)) failed with errno \(errno)")
            }
        }
        let mapped = unsafe mmap(nil, targetSize, PROT_READ | PROT_WRITE, MAP_SHARED, opened, 0)
        guard unsafe mapped != MAP_FAILED, let ptr = unsafe mapped else {
            close(opened)
            throw .mmapFailed("mmap(\(path), \(targetSize)) failed with errno \(errno)")
        }
        self.path = path
        self.fd = opened
        unsafe self.base = ptr
        self.capacity = targetSize
    }

    deinit {
        if let ptr = unsafe base {
            _ = unsafe munmap(ptr, capacity)
        }
        if fd >= 0 { _ = close(fd) }
    }

    /// Grows the backing file and remaps to at least `newCapacity` bytes.
    public func grow(to newCapacity: Int) throws(FormalStoreError) {
        guard newCapacity > capacity else { return }
        if let ptr = unsafe base {
            _ = unsafe msync(ptr, capacity, MS_SYNC)
            _ = unsafe munmap(ptr, capacity)
            unsafe base = nil
        }
        guard ftruncate(fd, off_t(newCapacity)) == 0 else {
            throw .ioError("ftruncate grow to \(newCapacity) failed with errno \(errno)")
        }
        let mapped = unsafe mmap(nil, newCapacity, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0)
        guard unsafe mapped != MAP_FAILED, let ptr = unsafe mapped else {
            throw .mmapFailed("remap to \(newCapacity) failed with errno \(errno)")
        }
        unsafe base = ptr
        capacity = newCapacity
    }

    /// Writes `bytes` at `offset`, checking bounds strictly.
    public func write(_ bytes: [UInt8], at offset: Int) throws(FormalStoreError) {
        guard offset >= 0, offset <= capacity, bytes.count <= capacity - offset, let ptr = unsafe base else {
            throw .outOfBounds(offset: offset, length: bytes.count, capacity: capacity)
        }
        if bytes.isEmpty { return }
        bytes.withUnsafeBytes { raw in
            if let src = raw.baseAddress {
                // SAFETY: bounds verified above (offset + bytes.count <= capacity).
                unsafe (ptr + offset).copyMemory(from: src, byteCount: bytes.count)
            }
        }
    }

    /// Reads `count` bytes from `offset`, checking bounds strictly.
    public func read(at offset: Int, count: Int) throws(FormalStoreError) -> [UInt8] {
        guard offset >= 0, count >= 0, offset <= capacity, count <= capacity - offset, let ptr = unsafe base else {
            throw .outOfBounds(offset: offset, length: count, capacity: capacity)
        }
        var out = [UInt8](repeating: 0, count: count)
        if count > 0 {
            out.withUnsafeMutableBytes { raw in
                if let dst = raw.baseAddress {
                    // SAFETY: bounds verified above (offset + count <= capacity).
                    unsafe dst.copyMemory(from: ptr + offset, byteCount: count)
                }
            }
        }
        return out
    }

    /// Flushes dirty mapped pages to disk via `msync`.
    public func sync() throws(FormalStoreError) {
        guard let ptr = unsafe base else { return }
        if unsafe msync(ptr, capacity, MS_SYNC) != 0 {
            throw .ioError("msync failed with errno \(errno)")
        }
    }
}
