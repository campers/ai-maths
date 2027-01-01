"""Integral polynomial checks for the starlike-linearity counterexample."""

from collections import defaultdict
from itertools import combinations, product
from math import prod


def check(x, why):
    if not x:
        raise AssertionError(why)


# A polynomial is a sparse integer combination of Laurent monomials.
# Extra variables are for tangent tags and homogeneous-cone parametrizations.
names = "eabcdzwtEABCDZWTj"
size = len(names)
zero = (0,) * size


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b))


def divides(a, b):
    return all(x <= y for x, y in zip(a, b))


class P:
    def __init__(self, d):
        self.d = {m: c for m, c in d.items() if c}

    def __add__(self, o):
        if isinstance(o, int):
            o = P({zero: o})
        d = self.d.copy()
        for m, c in o.d.items():
            d[m] = d.get(m, 0) + c
        return P(d)

    __radd__ = __add__

    def __neg__(self):
        return P({m: -c for m, c in self.d.items()})

    def __sub__(self, o):
        return self + -o

    def __rsub__(self, o):
        return -self + o

    def __mul__(self, o):
        if isinstance(o, int):
            return P({m: c * o for m, c in self.d.items()})
        d = {}
        for m, c in self.d.items():
            for n, b in o.d.items():
                k = plus(m, n)
                d[k] = d.get(k, 0) + c * b
        return P(d)

    __rmul__ = __mul__

    def __pow__(self, k):
        if k < 0:
            check(
                len(self.d) == 1 and next(iter(self.d.values())) == 1,
                "nonmonomial inverse",
            )
            return P({tuple(k * x for x in next(iter(self.d))): 1})
        return prod([self] * k, start=P({zero: 1}))

    def __eq__(self, o):
        return self.d == (o.d if isinstance(o, P) else P({zero: o}).d)

    def subst(self, mapping):
        def term(m, c):
            p = P({zero: c})
            for i, k in enumerate(m):
                if not k:
                    continue
                value = mapping.get(names[i], V[names[i]])
                if isinstance(value, int):
                    value = P({zero: value})
                p = p * value**k
            return p

        return sum((term(m, c) for m, c in self.d.items()), P({}))


V = {x: P({tuple(int(y == x) for y in names): 1}) for x in names}
e, a, b, c, d, z, w, t, E, A, B, C, D, Z, W, T, j = V.values()
eq = [a * b, c * d, b * z, c * z, a * w, d * w, z * w, a * e - t * z, b * e - t * w]


def LM(f):
    return max(f.d)


def mono(m):
    return P({m: 1})


check(all(f.d[LM(f)] == 1 for f in eq), "not monic")
check(
    [LM(g) for g in eq] == [LM(g) for g in eq[:7] + [a * e, b * e]],
    "wrong leading terms",
)
check(
    all(sum(LM(g)) == 2 and max(LM(g)) == 1 for g in eq),
    "initial ideal is not squarefree quadratic",
)


def reduce_poly(f):
    while f.d:
        lt = LM(f)
        for g in eq:
            lg = LM(g)
            if divides(lg, lt):
                f = f - f.d[lt] * mono(minus(lt, lg)) * g
                break
        else:
            break
    return f


def spoly(f, g):
    n, m = LM(f), LM(g)
    common = tuple(max(x, y) for x, y in zip(n, m))
    return mono(minus(common, n)) * f - mono(minus(common, m)) * g


pairs = list(combinations(eq, 2))
for f, g in pairs:
    check(reduce_poly(spoly(f, g)) == 0, "nonzero S-pair")
print(len(pairs), "Buchberger pairs reduce to zero over the integers")
check(reduce_poly(a * c * e) == reduce_poly(b * d * e) == 0, "cubic equations")
# Verify identity before reduction by expanding all 32 endpoint monomials.
lhs = (
    prod([A - a, B - b, C - c, D - d, E - e])
    + a * prod([B - b, C - c, D - d, E - e])
    + c * prod([A - a, B - b, D - d, E - e])
)
survived = 0
for sides in product((0, 1), repeat=5):
    left = {x for x, side in zip("abcde", sides) if side}
    right = set("abcde") - left
    mon = prod([V[x] if x in left else V[x.upper()] for x in "abcde"])
    coeff = lhs.d.get(LM(mon), 0)
    check(coeff == (-1) ** len(left) * (1 - ("a" in left) - ("c" in left)), "expansion")
    if any(set(q) <= S for S in (left, right) for q in ("ab", "cd", "ace", "bde")):
        continue
    check(coeff == 0, "surviving endpoint monomial")
    survived += 1
print("32 endpoint splits,", survived, "surviving, all with zero coefficient")


# The differential equations are the coefficients of j in f(x+jT).
def at_j(q, k):
    return P({m[:-1] + (0,): c for m, c in q.d.items() if m[-1] == k})


shift = {x: V[x] + j * V[x.upper()] for x in "abcdezwt"}
deq = [at_j(f.subst(shift), 1) for f in eq]
vals = {
    "a": j,
    "b": -j,
    "c": 0,
    "d": 0,
    "e": 0,
    "z": 0,
    "w": 0,
    "t": 1,
    "A": 1,
    "B": 1,
    "C": 1,
    "D": 1,
    "E": 1,
    "Z": j,
    "W": -j,
    "T": 0,
}
for f in eq + deq:
    u = f.subst(vals)
    check(at_j(u, 0) == at_j(u, 1) == 0, "dual-number relations")
p = a * B * C * D * E + c * A * B * D * E
check(p.subst(vals) == j, "dual-number witness")
print("18 dual-number equations hold, witness = epsilon")


# Check equality of the remaining chart ideals by retaining the supplied generators
# and reducing redundant monomials by them in the Laurent polynomial ring.
def chart(unit, sub, gens):
    im = [f.subst(sub) for f in eq]
    check(all(f in im or -f in im for f in gens), "missing chart equation " + unit)
    for h in im:
        if h in gens or -h in gens:
            continue
        for m in h.d:

            def div(g, m=m):
                return len(g.d) == 1 and all(
                    x <= y or label == unit for label, x, y in zip(names, LM(g), m)
                )

            check(any(div(g) for g in gens), "extra chart equation " + unit)
    print("chart", unit, "verified")


chart("a", {"b": 0, "w": 0, "e": t * z * a**-1}, [c * d, c * z])
chart("z", {"b": 0, "c": 0, "w": 0, "t": a * e * z**-1}, [])
chart("e", {"a": t * z * e**-1, "b": t * w * e**-1}, [c * d, c * z, d * w, z * w])
chart(
    "t",
    {"z": a * e * t**-1, "w": b * e * t**-1},
    [a * b, c * d, a * c * e * t**-1, b * d * e * t**-1],
)
chart("c", {"d": 0, "z": 0}, [a * b, a * w, a * e, b * e - t * w])
swap = {"a": b, "b": a, "c": d, "d": c, "z": w, "w": z}
check(all(f.subst(swap) in eq for f in eq), "symmetry")
# Rational decompositions at the vertex after clearing a common denominator.
# For target (a,b,c,d,e,z,w,t), Delta=bz-aw, H=be-wt;
# e1=zH/Delta, t1=aH/Delta.
delta = b * z - a * w
h = b * e - w * t
f1 = {
    "a": a * delta,
    "d": d * delta,
    "z": z * delta,
    "e": z * h,
    "t": a * h,
    "b": 0,
    "c": 0,
    "w": 0,
}
f2 = {
    "a": 0,
    "d": 0,
    "z": 0,
    "b": b * delta,
    "c": c * delta,
    "w": w * delta,
    "e": e * delta - z * h,
    "t": t * delta - a * h,
}
for f in eq:
    check(f.subst(f1) == f.subst(f2) == 0, "vertex summands")
for x, value in f1.items():
    check(value + f2[x] == delta * V[x], "vertex decomposition")
# At the c-axis, transverse cone plane and quadric.
g1 = {"a": a * w, "b": 0, "w": 0, "e": 0, "t": t * w - b * e}
g2 = {"a": 0, "b": b * w, "w": w * w, "e": e * w, "t": b * e}
for f in [a * b, a * w, a * e, b * e - t * w]:
    check(f.subst(g1) == f.subst(g2) == 0, "c-axis summands")
for x, value in g1.items():
    check(value + g2[x] == w * V[x], "c-axis decomposition")
for f in [a * b, c * d, a * c * e, b * d * e]:
    check(
        f.subst({"b": 0, "c": 0}) == f.subst({"a": 0, "d": 0, "e": 0}) == 0,
        "t-axis summands",
    )
print("symmetry and all three residual cone decompositions verified")


# A characteristic-independent upper bound. Capital letters are differentials.
# Each row is a consequence of I,dI,P,M with leading coefficient 1 over Z.
def word(s):
    return prod((V[x] for x in s), start=mono(zero))


def grev(m):
    return (sum(m),) + tuple(-m[names.index(x)] for x in "CTtDEeAWcaZBdbzw"[::-1])


def lead(f):
    check(all(m[-1] == 0 and min(m) >= 0 for m in f.d), "not in the 16-variable ring")
    key = max(f.d, key=grev)
    check(f.d[key] == 1, "not integrally monic")
    check(all(sum(key) == sum(m) for m in f.d), "inhomogeneous row")
    return key


M = a * c * B * D * E
rows = [s for pair in zip(eq, deq) for s in pair]
rows[17] = -rows[17]
rows.extend(
    [
        -p + E * A * B * rows[3] + C * D * E * rows[1],
        M - D * E * c * rows[1] + E * A * b * rows[3],
    ]
)
certs = [
    ("Zww", "w 13 -W 12"),
    ("Dww", "w 11 -W 10"),
    ("Abw", "w 1 -B 8"),
    ("Aww", "w 9 -W 8"),
    ("Bzz", "z 5 -Z 4"),
    ("Czz", "z 7 -Z 6"),
    ("Cdz", "z 3 -D 6"),
    ("eBz", "t 13 -z 17 -E 4 T 12"),
    ("Abb", "b 1 -B 0"),
    ("tBz", "b 15 -A 16 -E 0 t 5 T 4"),
    ("Cdd", "d 3 -D 2"),
    ("eBd", "t 11 -d 17 T 10"),
    ("AWb", "W 1 -B 9"),
    ("CZd", "Z 3 -D 7"),
    ("Eaa", "a 15 -A 14"),
    ("tAcw", "c 29 -tB 6"),
    ("Edbb", "b 31 -Bd 16 -tB 10"),
    ("tZBd", "A 31 -Bd 15 Ed 1"),
]
for expected, recipe in certs:
    seq = recipe.split()
    f = sum(
        (-1 if m.startswith("-") else 1) * word(m.lstrip("-")) * rows[int(i)]
        for m, i in zip(seq[::2], seq[1::2], strict=True)
    )
    check(lead(f) == LM(word(expected)), f"leading term {expected}")
    rows.append(f)
base_leads = [
    "ab",
    "aB",
    "cd",
    "Dc",
    "bz",
    "Zb",
    "cz",
    "cZ",
    "aw",
    "Wa",
    "dw",
    "Wd",
    "zw",
    "Wz",
    "ea",
    "eA",
    "eb",
    "tW",
    "CEABd",
    "CEAdb",
]
check(
    [lead(f) for f in rows[:20]] == [LM(word(r)) for r in base_leads], "first 20 leads"
)
leads = [lead(f) for f in rows]
check(
    len(leads) == 38
    and all(not divides(a, b) and not divides(b, a) for a, b in combinations(leads, 2)),
    "redundant leads",
)


# Hilbert numerator over the full set of variables, by inclusion-exclusion on lcms.
def numerator(gens):
    terms = {zero: 1}
    for u in gens:
        out = defaultdict(int, terms)
        for v, r in terms.items():
            out[tuple(map(max, u, v))] -= r
        terms = {k: r for k, r in out.items() if r}
    h = defaultdict(int)
    for k, r in terms.items():
        h[sum(k)] += r
    return {i: r for i, r in h.items() if r}


h = numerator([LM(f) for f in eq])
check(h == {0: 1, 2: -9, 3: 14, 4: -1, 5: -12, 6: 9, 7: -2}, "base numerator")
square = defaultdict(int)
for i, r in h.items():
    for n, s in h.items():
        square[i + n] += r * s
check(numerator(leads) == dict(square), "target Hilbert series")
for i in (18, 19):
    check(
        numerator(leads[:i] + leads[i + 1 :]) != dict(square), "unneeded extra relation"
    )
print(
    "38 integral leading terms, numerator equals square", dict(sorted(square.items()))
)
print("Removing either degree-five lead spoils the count")


# Verify the rank-two test over Z[t^{±1},T,A,...,E]. In the image a,b,j
# serve as formal x,y,u, respectively. Discard all cubic products of x,y,u.
def artin(f):
    out = P({})
    for m, r in f.d.items():
        i, k, h = (m[names.index(x)] for x in "abj")
        if i + k + h > 2:
            continue
        if max(i, k, h) < 2:
            out += r * mono(m)
            continue
        n = list(m)
        n[names.index("abj"[(i, k, h).index(2)])] = 0
        rep = -a * j if i == 2 else -b * j if k == 2 else -2 * a * b - a * j - b * j
        out += r * mono(tuple(n)) * rep
    return out


def extended(f):
    return (f.subst(shift) - f) * j**-1


endpoints = eq + [extended(f) for f in eq]
check(all(min(m) >= 0 for f in endpoints for m in f.d), "pole in divided difference")
check([at_j(f, 0) for f in endpoints[9:]] == deq, "wrong specialization")
lift = p + j * A * B * C * D * E
vals = {"a": A * a, "b": -B * (a + j), "c": C * b, "d": -D * (b + j), "e": E * b}
inv_t1 = (1 - j * T * t**-1 + (j * T * t**-1) ** 2) * t**-1
for base, aux in zip("ab", "zw", strict=True):
    vals[aux] = artin(vals[base] * vals["e"] * t**-1)
    vals[aux.upper()] = artin(
        inv_t1
        * (
            vals[base] * E
            + V[base.upper()] * vals["e"]
            + j * V[base.upper()] * E
            - vals[aux] * T
        )
    )
for f in endpoints:
    check(artin(f.subst(vals)) == 0, "failed extended relation")
prod5 = word("ABCDE")
check(artin(lift.subst(vals)) == prod5 * (a + b + j), "quartic lift")
check(artin(M.subst(vals)) == prod5 * a * b, "cubic lift")
check(artin((j * lift + 2 * M).subst(vals)) == 0, "parameter action")
check(artin((j * M).subst(vals)) == 0, "parameter kills cubic")
print("Ordinary two-generator lower witness over the truncated integer ring verified")
