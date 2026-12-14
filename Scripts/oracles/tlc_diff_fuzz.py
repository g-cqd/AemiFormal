import tempfile
#!/usr/bin/env python3
"""Random guarded-command TLA+ specs, exact Python reference (reachable set, invariant, deadlock) vs aformal tlc modes."""
import random, subprocess, sys, os, re, json, concurrent.futures as cf
A = os.environ.get("AFORMAL") or "aformal"
OUT = os.environ.get("ORACLE_OUT") or tempfile.mkdtemp(prefix="aformal-oracle-")
MODES = {"seq": [], "par": ["--workers", "4"], "frontier": ["--frontier-only"], "frontier-par": ["--frontier-only", "--workers", "4"], "spill": None}
class E:  # expression tree with TLA rendering and Python evaluation (TLA semantics: floor div, nonneg mod)
    def __init__(s, k, *a): s.k, s.a = k, a
    def tla(s):
        k, a = s.k, s.a
        if k == "c": return str(a[0]) if a[0] >= 0 else f"(0 - {-a[0]})"
        if k == "v": return a[0]
        if k == "ite": return f"(IF {a[0].tla()} THEN {a[1].tla()} ELSE {a[2].tla()})"
        if k == "not": return f"(~{a[0].tla()})"
        return f"({a[0].tla()} {k} {a[1].tla()})"
    def ev(s, st):
        k, a = s.k, s.a
        if k == "c": return a[0]
        if k == "v": return st[a[0]]
        if k == "ite": return a[1].ev(st) if a[0].ev(st) else a[2].ev(st)
        if k == "not": return not a[0].ev(st)
        x = a[0].ev(st)
        if k == "/\\": return x and a[1].ev(st)
        if k == "\\/": return x or a[1].ev(st)
        if k == "=>": return (not x) or a[1].ev(st)
        y = a[1].ev(st)
        return {"+": lambda: x + y, "-": lambda: x - y, "*": lambda: x * y, "%": lambda: x % y, "<": lambda: x < y, "<=": lambda: x <= y,
                "=": lambda: x == y, "/=": lambda: x != y, ">": lambda: x > y, ">=": lambda: x >= y}[k]()
def gen(seed):
    r = random.Random(seed); nv = r.randint(1, 3); vs = [f"v{i}" for i in range(nv)]; M = r.randint(2, 6)
    def ie(d):
        if d == 0 or r.random() < 0.3: return E("v", r.choice(vs)) if r.random() < 0.6 else E("c", r.randint(-2, 4))
        k = r.random()
        if k < 0.6: return E(r.choice(["+", "-", "*"]), ie(d - 1), ie(d - 1))
        if k < 0.8: return E("%", ie(d - 1), E("c", r.randint(1, 4)))
        return E("ite", be(d - 1), ie(d - 1), ie(d - 1))
    def be(d):
        if d == 0 or r.random() < 0.5: return E(r.choice(["<", "<=", "=", "/=", ">", ">="]), ie(1), ie(1))
        k = r.random()
        if k < 0.2: return E("not", be(d - 1))
        return E(r.choice(["/\\", "\\/", "=>"]), be(d - 1), be(d - 1))
    init = {v: sorted(set(r.randint(0, M - 1) for _ in range(r.randint(1, 2)))) for v in vs}
    acts = []
    for _ in range(r.randint(1, 4)):
        guard = be(1); upd = {}
        for v in vs:
            if r.random() < 0.6: upd[v] = E("%", ie(2), E("c", M))    # keeps state space finite: 0..M-1
        acts.append((guard, upd))
    inv = be(2)
    return vs, init, acts, inv
def render(vs, init, acts, inv):
    L = ["---- MODULE M ----", "EXTENDS Integers", "VARIABLES " + ", ".join(vs)]
    L.append("Init == " + " /\\ ".join(f"{v} \\in {{{', '.join(map(str, init[v]))}}}" for v in vs))
    al = []
    for g, upd in acts:
        parts = [g.tla()] + [f"{v}' = {upd[v].tla()}" if v in upd else f"{v}' = {v}" for v in vs]
        al.append("(" + " /\\ ".join(parts) + ")")
    L.append("Next == " + " \\/ ".join(al)); L.append("Inv == " + inv.tla()); L.append("====")
    return "\n".join(L) + "\n"
def reference(vs, init, acts, inv):
    import itertools
    front = [dict(zip(vs, c)) for c in itertools.product(*[init[v] for v in vs])]
    seen = {tuple(s[v] for v in vs) for s in front}; violated = False; deadlock = False; trans = 0
    # BFS: TLC stops at the first violation; we compute level-by-level to decide verdict only
    for s in front:
        if not inv.ev(s): violated = True
    while front and not violated:
        nxt = []
        for s in front:
            succ = []
            for g, upd in acts:
                if g.ev(s):
                    t = dict(s)
                    for v, e in upd.items(): t[v] = e.ev(s)
                    succ.append(t)
            if not succ: deadlock = True
            for t in succ:
                trans += 1; key = tuple(t[v] for v in vs)
                if key not in seen:
                    seen.add(key); nxt.append(t)
                    if not inv.ev(t): violated = True
        front = nxt
    return violated, deadlock, len(seen)
def run_mode(path, cfg, mode, seed):
    args = MODES[mode]
    if args is None:
        d = os.path.join(OUT, f"spill-{seed}"); os.makedirs(d, exist_ok=True); args = ["--disk-spill", d]
    try: p = subprocess.run([A, "tlc", path, cfg] + args, capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired: return ("timeout", None)
    out = p.stdout + p.stderr
    if "Invariant Inv is violated" in out: return ("violated", None)
    if re.search(r"[Dd]eadlock", out) and "No error" not in out: return ("deadlock", None)
    if "Temporal" in out or "violated" in out: return ("other-violation", None)
    m = re.search(r"No error has been found\.\s+(\d+) distinct states", out)
    if m: return ("ok", int(m.group(1)))
    return ("error:" + out.strip().split("\n")[-1][:70], None)
def one(seed):
    vs, init, acts, inv = gen(seed); src = render(vs, init, acts, inv)
    path = os.path.join(OUT, f"s{seed}.tla"); cfg = os.path.join(OUT, "std.cfg"); open(path, "w").write(src)
    try: violated, deadlock, n = reference(vs, init, acts, inv)
    except ZeroDivisionError: os.remove(path); return seed, "ref-skip", {}
    want = "violated" if violated else None
    res = {m: run_mode(path, cfg, m, seed) for m in MODES}; bad = {}
    for m, (verdict, cnt) in res.items():
        if violated:
            if verdict not in ("violated", "deadlock"): bad[m] = f"MISSED-VIOLATION got {verdict} {cnt}"
        else:
            if verdict == "violated": bad[m] = "FALSE-VIOLATION"
            elif verdict == "ok" and deadlock: bad[m] = "MISSED-DEADLOCK"
            elif verdict == "deadlock" and not deadlock: bad[m] = "FALSE-DEADLOCK"
            elif verdict == "ok" and cnt != n: bad[m] = f"STATE-COUNT {cnt} vs ref {n}"
            elif verdict.startswith("error") or verdict == "timeout": bad[m] = verdict
    if not bad: os.remove(path)
    return seed, ("bad" if bad else "agree"), bad
if __name__ == "__main__":
    start, n = int(sys.argv[1]), int(sys.argv[2]); open(os.path.join(OUT, "std.cfg"), "w").write("INIT Init\nNEXT Next\nINVARIANT Inv\n")
    stats = {}; examples = []
    with cf.ThreadPoolExecutor(max_workers=5) as ex:
        for seed, kind, bad in ex.map(one, range(start, start + n)):
            stats[kind] = stats.get(kind, 0) + 1
            for m, b in bad.items():
                key = m + ":" + re.sub(r"\d+", "N", b)[:40]; stats[key] = stats.get(key, 0) + 1
            if bad and len(examples) < 12: examples.append((seed, bad))
    print(json.dumps(stats, sort_keys=True, indent=0).replace("\n", " "))
    for e in examples: print("  ", e)
