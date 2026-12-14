import tempfile
#!/usr/bin/env python3
"""Structured generator aimed at the non-certified fast paths: top-level bound facts, definitional equalities,
   AC-normalised arithmetic/bitwise terms with repeated operands and constants. No define-fun (keeps simplifier on)."""
import random, sys, os, json, subprocess, concurrent.futures as cf
import smt_diff_fuzz as gen
OUT = gen.OUT
def lit(r, w, small=False):
    cands = [0, 1, 2, 10, 255, (1 << (w - 1)) - 1, 1 << (w - 1), (1 << w) - 1, (1 << w) - 16, r.getrandbits(w), r.getrandbits(8)]
    v = r.choice(cands[:5] if small else cands) & ((1 << w) - 1)
    return f"(_ bv{v} {w})" if r.random() < 0.5 else ("#x" + format(v, f"0{w // 4}x") if w % 4 == 0 else "#b" + format(v, f"0{w}b"))
def script(seed, mode):
    r = random.Random(seed); w = r.choice({"narrow": [32, 64], "sub32": [4, 8, 16, 24, 31], "odd": [33, 48, 63]}.get(mode, [4, 8, 16, 32]))
    names = [f"x{i}" for i in range(r.randint(2, 5))]
    L = ["(set-logic QF_BV)"] + [f"(declare-const {n} (_ BitVec {w}))" for n in names] + ["(declare-const p Bool)"]
    V = lambda: r.choice(names)
    cmp_ = ["bvule", "bvult", "bvuge", "bvugt", "bvsle", "bvslt", "bvsge", "bvsgt", "="]
    def atom():
        k = r.random()
        if k < 0.35: a, b = V(), lit(r, w); return f"({r.choice(cmp_)} {a} {b})" if r.random() < 0.7 else f"({r.choice(cmp_)} {b} {a})"
        if k < 0.60: return f"({r.choice(cmp_)} {V()} {V()})"
        if k < 0.75: a = V(); return f"(= {a} (bvadd {V()} {lit(r, w, True)}))" if r.random() < 0.5 else f"(= (bvadd {lit(r, w, True)} {V()}) {a})"
        if k < 0.85: return f"(= {V()} (ite {r.choice(['p', '(not p)', f'(bvult {V()} {V()})'])} {V()} {V()}))"
        return f"(= {V()} {term(2)})"
    def term(d):
        if d == 0 or r.random() < 0.2: return V() if r.random() < 0.7 else lit(r, w)
        k = r.random()
        if k < 0.45:
            op = r.choice(["bvadd", "bvmul", "bvand", "bvor", "bvxor", "bvsub"])
            a = term(d - 1); b = a if r.random() < 0.2 else term(d - 1)
            return f"({op} {a} {b})"
        if k < 0.6: return f"({r.choice(['bvnot', 'bvneg'])} {term(d - 1)})"
        if k < 0.75: return f"({r.choice(['bvshl', 'bvlshr', 'bvashr', 'bvudiv', 'bvurem', 'bvsdiv', 'bvsrem'])} {term(d - 1)} {term(d - 1)})"
        if k < 0.85: return f"(ite ({r.choice(cmp_)} {term(d - 1)} {term(d - 1)}) {term(d - 1)} {term(d - 1)})"
        h = r.randint(1, w - 1)
        return f"(concat ((_ extract {w - 1} {h}) {term(d - 1)}) ((_ extract {h - 1} 0) {term(d - 1)}))" if r.random() < 0.5 else f"((_ {r.choice(['zero_extend', 'sign_extend'])} {w - h}) ((_ extract {h - 1} 0) {term(d - 1)}))"
    def goal(): return f"({r.choice(cmp_)} {term(2)} {term(2)})"
    facts = [atom() for _ in range(r.randint(1, 5))]
    shape = r.random()
    if shape < 0.35:
        for f in facts: L.append(f"(assert {f})")
        L.append(f"(assert (not {goal()}))" if r.random() < 0.6 else f"(assert {goal()})")
    elif shape < 0.7:
        L.append(f"(assert (not (=> (and {' '.join(facts)} true) {goal()})))")
    else:
        L.append(f"(assert (and {' '.join(facts)} (not {goal()})))")
        if r.random() < 0.3: L.append("(push 1)"); L.append(f"(assert {atom()})"); L.append("(check-sat)"); L.append("(pop 1)")
    L.append("(check-sat)")
    return "\n".join(L) + "\n"
def one(args):
    mode, seed = args; src = script(seed, mode)
    d = os.path.join(OUT, "work"); os.makedirs(d, exist_ok=True); path = os.path.join(d, f"struct-{mode}-{seed}.smt2"); open(path, "w").write(src)
    zc, zo, _ = gen.run([gen.Z3, "-T:10"], path, 15); ac, ao, ae = gen.run([gen.AFORMAL, "smt-check"], path, 20)
    kind = "agree"
    if zc != 0 or any(x not in ("sat", "unsat") for x in zo): kind = "z3-skip"
    elif ac == "timeout": kind = "af-timeout"
    elif ac != 0: kind = "af-error:" + ae.strip().split("\n")[-1][:80]
    elif ao != zo: kind = "FALSE-UNSAT" if any(a == "unsat" and z == "sat" for a, z in zip(ao, zo)) else "FALSE-SAT"
    if kind in ("agree", "z3-skip", "af-timeout"): os.remove(path)
    return seed, kind
if __name__ == "__main__":
    mode, start, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); stats = {}; bad = []
    with cf.ThreadPoolExecutor(max_workers=6) as ex:
        for seed, kind in ex.map(one, [(mode, s) for s in range(start, start + n)]):
            stats[kind] = stats.get(kind, 0) + 1
            if kind.startswith("FALSE"): bad.append((seed, kind))
    print("struct", mode, json.dumps(stats, sort_keys=True)); print("  first:", bad[:15])
    open(os.path.join(OUT, "runs.log"), "a").write(json.dumps({"profile": "struct-" + mode, "start": start, "n": n, "stats": stats, "bad": bad}) + "\n")
