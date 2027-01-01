"""Exact degree controls for the order-seven family of C1267-C1272.

Python 3.11+, standard library. Run --sweep for all integers in the
first five pairs of intervals. A modular pass requires unchanged degree and irreducible reduction.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from product_degrees import add, irreducible, mul, polynomial, primitive, value
from product_tail import FIRST, S, L, D, test, boundary, bridge_polynomial

RHO = Q(446120, 142623)
DET = (14, -2)


def coefficients(n, second):
    """Return integral coefficients of m F or (11m)^2 F, m=N-6."""
    prev, U = (), (1,)
    for _ in range(1, n):
        prev, U = U, add((1, (0,)+U), (-1, mul(DET, prev)))
    V = mul(DET, prev) if prev else ()
    if second:
        R = add((7, U), (-1, V))
        J = add((1, mul((-7, 9), U)), (-8, V))
    else:
        R = add((689, U), (-587, V))
        J = add((1, mul((-7529, 1863), U)), (-1276, V))
    # F=F0+c*F1+c^2*F2, with E=R+P*c, P=0 in the first case.
    F0 = add((1, mul((15, -1), mul(R, R))),
             (-2, mul((-3, 1), mul(R, J))))
    F1 = mul((4,), add((1, mul(J, J)), (-1, mul(R, J))))
    if not second:
        return add((36, F1)), F0, ()
    p = 4*16**n*7452   # P=p/11
    mid = add((121, F1), (22*p, mul((15, -1), R)),
              (-22*p, mul((-3, 1), J)))
    low = add((p*p, (15, -1)), (-44*p, J))
    return add((36**2, low)), add((36, mid)), add((121, F0))


def specialize(polys, m):
    a, b, c = polys
    return add((1, a), (m, b), (m*m, c))


def convert(f):
    """Homogeneous substitution T=(7-15d)/(1-d)."""
    P = (f[-1],)
    den = (1,)
    for a in reversed(f[:-1]):
        den = mul(den, (1, -1))
        P = add((1, mul((7, -15), P)), (a, den))
    return primitive(P)


def v2(k):
    assert k
    return (k & -k).bit_length()-1


def initial(f, n):
    """Weights multiplied by the common denominator 2n-2."""
    weights = [(n*i+(2*n-2)*v2(k), i) for i, k in enumerate(f) if k]
    m = min(weights)[0]
    return tuple(i for w, i in weights if w == m)


def examples():
    comparisons, polygons = 0, 0
    for n in (*range(1, 17), 32, 64, 128):
        for second in (False, True):
            polys = coefficients(n, second)
            for k in (2, 3, 4):
                # Valuation and change-of-variable checks do not require
                # the substituted integer to belong to the given interval.
                m = 28151 << k
                f = specialize(polys, m)
                assert len(f) == 2*n+1
                if n <= 16:
                    g = (bridge_polynomial(m+6, n) if second else
                         polynomial("II", n, Q(36, m)))
                    r = convert(f)
                    assert r == g or tuple(-x for x in r) == g
                    comparisons += 1
                if n > 1 and not (n & (n-1)):
                    shape = initial(f, n)
                    assert shape[0] == 0 and shape[-1] == 2*n-2
                    polygons += 1
    assert comparisons == 96 and polygons == 42
    print(f"Polynomial matches {comparisons}, Newton edges {polygons}")

    N = 152772
    d = Q(670397, 3323309)
    f = polynomial("II", 1, Q(36, N-6))
    assert f == (28176115513, -211842250217, 357747567232)
    assert value(f, d) == value(f, Q(42029, 107648)) == 0
    assert test(N, d)[0] and not test(N, d+Q(1, 10**50))[0]
    assert boundary(1, L) >= N and d < D < Q(42029, 107648)
    print(f"Degree drop at N={N}: d={d}")
    # C1271, using rational boundary enclosures rounded to integers.
    u, v = Q(777, 190), Q(4415, 689)
    up = (Q(7, 4)-1/(u-3))/((RHO-1)*D**2)
    kappa = (5-u)*(v-u)/((v-5)*((2-S)/D**2+up))
    L0 = (v-u)/(v-5)
    B0 = up*kappa/(u-3)
    C = 8352*L0*L*B0*(1-1/RHO)
    vp = (1/(v-3)-Q(7, 4))/((1-1/RHO)*D**2)
    B1 = kappa*(vp/(v-5)-(vp+(2-S)/D**2)/(v-u))
    shift = -1/(RHO-1)-B1/B0
    for n in (3, 6, 12, 24, 32):
        width = boundary(n+1, Q(1))-boundary(n, L)
        quotient = width/(C*n*(L/RHO)**n)
        print(f"n={n:2d}, intermediate length {width}, ratio {float(quotient):.8f}")
        assert abs(quotient-1) < Q(3, n)
        second_order = n*(quotient-1)
        if n == 32:
            assert abs(second_order-shift) < Q(1, 10**9)
            print(f"Second-order coefficient {float(second_order):.10f}, "
                  f"predicted {float(shift):.10f}")


def survivors(coeffs, n, lower, upper, limit):
    """Modular sieve. Bit i represents N=lower+i with m=N-6."""
    width = upper-lower+1
    mask = (1 << width)-1
    for p in range(2, limit):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        if isinstance(mask, int) and mask.bit_count() < 1500:
            # For the sparse tail, visit each surviving integer once.
            mask = [i*8+j for i, byte in enumerate(mask.to_bytes((width+7)//8, "little"))
                    if byte for j in range(8) if byte >> j & 1]
        residues = range(p) if isinstance(mask, int) else {i % p for i in mask}
        bad = set()
        for i in residues:
            f = specialize(coeffs, (lower+i-6) % p)
            if len(f) != 2*n+1 or not irreducible(f, p):
                bad.add(i)
        if isinstance(mask, int):
            if len(bad) == p:
                continue
            # A block of p bytes represents 8 complete periods.
            period = bytes(sum(1 << j for j in range(8) if (8*i+j) % p in bad)
                           for i in range(p))
            mask &= int.from_bytes(period*((width+8*p-1)//(8*p)), "little")
        else:
            mask = [i for i in mask if i % p in bad]
        if not mask:
            return p, []
    assert isinstance(mask, list)
    return p, [lower+i for i in mask]


def sweep():
    first = FIRST
    found = []
    for n in range(1, 6):
        last, next_start = boundary(n, L), boundary(n+1, Q(1))+1
        for lower, upper, second in ((first, last, False), (last+1, next_start-1, True)):
            coeffs = coefficients(n, second)
            if n == 1:
                for N in range(lower, upper+1):
                    a, b, c = specialize(coeffs, N-6)
                    disc = b*b-4*a*c
                    assert c and disc > 0
                    if isqrt(disc)**2 == disc:
                        found.append(N)
                print(f"Quadratics {lower}..{upper}, cumulative degree drops {found}")
                continue

            # A single prime certificate suffices per integer. Cache by
            # residue class and investigate any survivors separately.
            p, remaining = survivors(coeffs, n, lower, upper, 2500)
            print(f"Degree {2*n}, {lower}..{upper}, last prime {p}, survivors {len(remaining)}")
            assert not remaining, remaining[:20]
        first = next_start
    assert found == [152772] and first == 93879803
    print(f"{first-FIRST} integers, one degree drop")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sweep", action="store_true")
    options = parser.parse_args()
    examples()
    if options.sweep:
        sweep()
