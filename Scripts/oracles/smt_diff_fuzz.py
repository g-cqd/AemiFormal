import tempfile
#!/usr/bin/env python3
"""Random well-sorted QF_BV / QF_ABV / QF_UF script generator + differential runner (aformal vs z3)."""
import random, subprocess, sys, os, json, concurrent.futures as cf, hashlib
AFORMAL = os.environ.get("AFORMAL") or "aformal"
Z3 = os.environ.get("Z3") or __import__("shutil").which("z3") or "/opt/homebrew/bin/z3"
OUT = os.environ.get("ORACLE_OUT") or tempfile.mkdtemp(prefix="aformal-oracle-")

class G:
    def __init__(s, seed, profile):
        s.r = random.Random(seed); s.p = profile
        s.widths = s.r.sample(profile["widths"], k=min(len(profile["widths"]), s.r.randint(1, 3)))
        s.vars = {}   # name -> sort ('B' or int width or ('A',iw,ew))
        s.funs = {}   # name -> (params, result)  (UF)
        s.defs = {}   # name -> (params, result)  (define-fun)
        s.lines = []; s.n = 0
    def fresh(s, pfx):
        s.n += 1; return f"{pfx}{s.n}"
    def lit(s, w):
        v = s.r.choice([0, 1, (1 << w) - 1, 1 << (w - 1), (1 << (w - 1)) - 1, s.r.getrandbits(w)]) & ((1 << w) - 1)
        k = s.r.random()
        if k < 0.4 and w % 4 == 0: return "#x" + format(v, f"0{w//4}x")
        if k < 0.8: return "#b" + format(v, f"0{w}b")
        return f"(_ bv{v} {w})"
    def scope_vars(s, sort, env):
        c = [n for n, t in env.items() if t == sort]
        return c
    def term(s, sort, d, env):
        r = s.r
        if d <= 0 or r.random() < 0.12:
            c = s.scope_vars(sort, env)
            if c and r.random() < 0.75: return r.choice(c)
            if sort == 'B': return r.choice(["true", "false"])
            if isinstance(sort, int): return s.lit(sort)
            # array leaf
            if c: return r.choice(c)
            _, iw, ew = sort
            return f"((as const (Array (_ BitVec {iw}) (_ BitVec {ew}))) {s.lit(ew)})"
        if r.random() < 0.08:  # let
            k = r.randint(1, 3); bs = []; env2 = dict(env)
            for _ in range(k):
                so = s.rsort(); nm = r.choice([s.fresh("l")] + [n for n in env if r.random() < 0.3][:1])
                if any(nm == b[0] for b in bs): nm = s.fresh("l")
                bs.append((nm, so, s.term(so, d - 1, env)))   # parallel: values use OUTER env
            for nm, so, _ in bs: env2[nm] = so
            body = s.term(sort, d - 1, env2)
            return "(let (" + " ".join(f"({nm} {t})" for nm, _, t in bs) + ") " + body + ")"
        if r.random() < 0.10:
            a = s.term(sort, d - 1, env); b = s.term(sort, d - 1, env)
            return f"(ite {s.term('B', d - 1, env)} {a} {b})"
        # user function application
        cands = [(n, ps) for n, (ps, res) in list(s.funs.items()) + list(s.defs.items()) if res == sort]
        if cands and r.random() < 0.15:
            n, ps = r.choice(cands)
            if not ps: return n
            return "(" + n + " " + " ".join(s.term(p, d - 1, env) for p in ps) + ")"
        if sort == 'B': return s.bterm(d, env)
        if isinstance(sort, int): return s.bvterm(sort, d, env)
        return s.aterm(sort, d, env)
    def rsort(s):
        k = s.r.random()
        if k < 0.25: return 'B'
        return s.r.choice(s.widths)
    def bterm(s, d, env):
        r = s.r; k = r.random(); T = lambda so: s.term(so, d - 1, env)
        if k < 0.30:
            op = r.choice(["and", "or", "xor", "=>", "=", "distinct"])
            n = r.choice([2, 2, 2, 3, 4]) if s.p.get("nary", True) else 2
            if op == "distinct" and n > 2: n = 2
            return f"({op} " + " ".join(T('B') for _ in range(n)) + ")"
        if k < 0.38: return f"(not {T('B')})"
        w = r.choice(s.widths)
        if k < 0.80:
            op = r.choice(["bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge"])
            return f"({op} {T(w)} {T(w)})"
        if k < 0.95 or not s.p.get("arrays"):
            op = r.choice(["=", "=", "distinct"])
            n = r.choice([2, 2, 2, 3]) if s.p.get("nary", True) else 2
            return f"({op} " + " ".join(T(w) for _ in range(n)) + ")"
        so = ('A', r.choice(s.widths), r.choice(s.widths))
        return f"(= {T(so)} {T(so)})" if s.p.get("arrayeq") else f"(= {T(so[2])} (select {T(so)} {T(so[1])}))"
    def bvterm(s, w, d, env):
        r = s.r; k = r.random(); T = lambda so: s.term(so, d - 1, env)
        if k < 0.38:
            op = r.choice(["bvadd", "bvsub", "bvmul", "bvand", "bvor", "bvxor"])
            n = r.choice([2, 2, 2, 3]) if (s.p.get("nary", True) and op != "bvsub") else 2
            return f"({op} " + " ".join(T(w) for _ in range(n)) + ")"
        if k < 0.52:
            op = r.choice(["bvudiv", "bvurem", "bvsdiv", "bvsrem"])
            return f"({op} {T(w)} {T(w)})"
        if k < 0.64:
            op = r.choice(["bvshl", "bvlshr", "bvashr"])
            return f"({op} {T(w)} {T(w)})"
        if k < 0.72: return f"({r.choice(['bvnot', 'bvneg'])} {T(w)})"
        if k < 0.80:   # extract from wider
            ws = [x for x in s.widths if x >= w]
            W = r.choice(ws) if ws else w
            lo = r.randint(0, W - w)
            return f"((_ extract {lo + w - 1} {lo}) {T(W)})"
        if k < 0.88:   # extend from narrower
            ws = [x for x in s.widths if x <= w]
            W = r.choice(ws) if ws else w
            return f"((_ {r.choice(['zero_extend', 'sign_extend'])} {w - W}) {T(W)})"
        if k < 0.94:   # concat
            parts = [(a, w - a) for a in s.widths if (w - a) in s.widths]
            if parts:
                a, b = r.choice(parts); return f"(concat {T(a)} {T(b)})"
            return f"(bvadd {T(w)} {T(w)})"
        if s.p.get("arrays"):
            so = ('A', r.choice(s.widths), w)
            return f"(select {T(so)} {T(so[1])})"
        return f"(bvmul {T(w)} {T(w)})"
    def aterm(s, so, d, env):
        r = s.r; _, iw, ew = so; T = lambda x: s.term(x, d - 1, env)
        if r.random() < 0.7: return f"(store {T(so)} {T(iw)} {T(ew)})"
        return s.term(so, 0, env)
    def sortstr(s, so):
        if so == 'B': return "Bool"
        if isinstance(so, int): return f"(_ BitVec {so})"
        return f"(Array (_ BitVec {so[1]}) (_ BitVec {so[2]}))"
    def script(s):
        r = s.r; p = s.p
        logic = "QF_AUFBV" if p.get("uf") else "QF_ABV" if p.get("arrays") else "QF_BV"
        L = [f"(set-logic {logic})"]
        for _ in range(r.randint(1, p.get("maxvars", 4))):
            so = s.rsort(); n = s.fresh("v"); s.vars[n] = so
            L.append(f"(declare-const {n} {s.sortstr(so)})" if r.random() < 0.6 else f"(declare-fun {n} () {s.sortstr(so)})")
        if p.get("arrays"):
            for _ in range(r.randint(1, 2)):
                so = ('A', r.choice(s.widths), r.choice(s.widths)); n = s.fresh("a"); s.vars[n] = so
                L.append(f"(declare-const {n} {s.sortstr(so)})")
        if p.get("uf"):
            for _ in range(r.randint(1, 2)):
                ps = [s.rsort() for _ in range(r.randint(1, 2))]; res = s.rsort(); n = s.fresh("f")
                L.append(f"(declare-fun {n} ({' '.join(s.sortstr(x) for x in ps)}) {s.sortstr(res)})"); s.funs[n] = (ps, res)
        if True:
            for _ in range(r.randint(0, 2) if p.get("defs", True) else 0):
                ps = [(r.choice([s.fresh("p")] + ([x for x in s.vars][:1] if r.random() < 0.3 else [])), s.rsort()) for _ in range(r.randint(0, 2))]
                if len({a for a, _ in ps}) != len(ps): continue
                res = s.rsort(); env = dict(s.vars); env.update(dict(ps)); n = s.fresh("d")
                body = s.term(res, p["depth"] - 1, env)
                L.append(f"(define-fun {n} ({' '.join(f'({a} {s.sortstr(b)})' for a, b in ps)}) {s.sortstr(res)} {body})"); s.defs[n] = ([b for _, b in ps], res)
        depth = 0; checks = 0
        for _ in range(r.randint(1, p.get("maxcmds", 5))):
            k = r.random()
            if k < 0.12 and p.get("pushpop", True): L.append("(push 1)" if r.random() < 0.7 else "(push)"); depth += 1
            elif k < 0.2 and depth > 0: L.append("(pop 1)"); depth -= 1
            elif k < 0.3 and checks < 3: L.append("(check-sat)"); checks += 1
            else: L.append(f"(assert {s.term('B', p['depth'], s.vars)})")
        L.append("(check-sat)")
        return "\n".join(L) + "\n"

PROFILES = {
  "bv-small": dict(widths=[1, 2, 3, 4, 5, 8], depth=4),
  "bv-deep":  dict(widths=[2, 3, 4, 8], depth=6, maxcmds=3),
  "bv-wide":  dict(widths=[8, 16, 32, 64], depth=3, maxcmds=3),
  "bv-odd":   dict(widths=[1, 7, 9, 13, 33, 65], depth=3, maxcmds=3),
  "abv":      dict(widths=[1, 2, 3, 4], depth=4, arrays=True),
  "abv-eq":   dict(widths=[1, 2, 3], depth=3, arrays=True, arrayeq=True),
  "ufbv":     dict(widths=[1, 2, 3, 4], depth=4, uf=True, arrays=True),
  "uf":       dict(widths=[1, 2, 4], depth=4, uf=True),
}
def run(cmd, path, timeout):
    try:
        p = subprocess.run(cmd + [path], capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout.split(), (p.stderr or "")[:200]
    except subprocess.TimeoutExpired:
        return "timeout", [], ""
def one(args):
    prof, seed = args
    src = G(seed, PROFILES[prof]).script()
    d = os.path.join(OUT, "work"); os.makedirs(d, exist_ok=True)
    path = os.path.join(d, f"{prof}-{seed}.smt2"); open(path, "w").write(src)
    zc, zo, ze = run([Z3, "-T:10"], path, 15)
    ac, ao, ae = run([AFORMAL, "smt-check"], path, 20)
    kind = "agree"
    if zc != 0 or any(x not in ("sat", "unsat") for x in zo): kind = "z3-skip"
    elif ac == "timeout": kind = "af-timeout"
    elif ac != 0: kind = "af-error:" + ae.strip().split("\n")[-1][:90]
    elif ao != zo: kind = "MISMATCH"
    if kind == "agree" or kind == "z3-skip": os.remove(path)
    return prof, seed, kind, zo, ao
if os.environ.get("DEFS") == "0":
    for _p in PROFILES.values(): _p["defs"] = False
if os.environ.get("NARY") == "0":
    for _p in PROFILES.values(): _p["nary"] = False
if __name__ == "__main__":
    prof = sys.argv[1]; start = int(sys.argv[2]); n = int(sys.argv[3])
    stats = {}; bad = []
    with cf.ThreadPoolExecutor(max_workers=6) as ex:
        for prof_, seed, kind, zo, ao in ex.map(one, [(prof, s) for s in range(start, start + n)]):
            key = kind if not kind.startswith("af-error") else kind
            stats[key] = stats.get(key, 0) + 1
            if kind == "MISMATCH": bad.append((seed, zo, ao))
    print(prof, json.dumps(stats, sort_keys=True))
    for b in bad[:12]: print("  MISMATCH seed", b[0], "z3", b[1], "aformal", b[2])
    with open(os.path.join(OUT, "runs.log"), "a") as f:
        f.write(json.dumps({"profile": prof, "start": start, "n": n, "stats": stats, "mismatch": bad}) + "\n")
