"""Check algebraic degree examples in PRODUCT_DEGREES.md using exact rationals.

Python 3.11+. By default only standard-library arithmetic. --compare calls
the independent finite-history threshold solver on the small test cases.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import ceil, floor, gcd, isqrt, lcm
from pathlib import Path
import sys


# W, x, z, a, b. All examples have y=x+1.
DATA = {
    "Q": (3, 1, Q(20, 7), Q(1, 2), Q(1, 8)),
    "I": (Q(5, 2), 1, Q(9, 4), Q(1, 2), Q(1, 30)),
    "II": (6, 3, 5, Q(1, 4), Q(1, 116)),
}


def start(key):
    """Derive the costs from the previous two compulsory records."""
    W, x, z, a, b = map(Q, DATA[key])
    y = x+1
    lam = x/(1-a)
    h = a*(W-1)/(W-x-a)
    assert lam == y
    S = h
    L = (W-x)/a
    height = [a, (W-y)/L, (W-z)/L]
    p = a-b
    q = a*p-b
    starts = [p, Q(1)] if key == "Q" else [q, p, Q(1)]
    for i, j in zip(starts, starts[1:]):
        ell = j/i
        T = x + a*ell
        assert lam <= T <= W and T <= ell and T < z
        assert (2-S)/(1+T) > (2-h)/(1+W)
        height = [max(old, T-r)/ell for r, old in zip((x, y, z), height)]
        S = (S+T-1)/ell
    assert height[:2] == [a, b]
    assert S == {"Q": Q(3, 4), "I": Q(53, 60), "II": Q(587, 638)}[key]
    assert height[2] == (Q(3, 224) if key == "Q" else b*(W-z)/(W-y))
    return W, x, z, a, b, h, T, S, height[2]


def history(key, n, d):
    W, x, z, a, b, h, last, s, g = start(key)
    P = Q(1)
    ratios = []
    charges = [s]
    for j in range(n+1):
        T = (2-s)/d-1
        ratios.append(T)
        if j != n:
            L = (T-x)/a
            s = (s+T-1)/L
            charges.append(s)
            P *= L
    R = 1+(T-1)/s
    return ratios, charges, P, R


def check_margins(key, n, d, c):
    W, x, z, a, b, h, last, s0, g = start(key)
    ratios, charges, P, R = history(key, n, d)
    T = ratios[-1]
    assert (x+1)*d < 1 and d < (2-h)/(1+W)
    assert all(u > v for u, v in zip(charges, charges[1:]))
    assert last <= ratios[0] and ratios[-2] < z < T < W
    assert (ratios[0]-x)/a <= (ratios[0]-x-1)/b
    assert T < R < min((T-x)/a, (T-x-1)/b)
    assert (W-z)/c >= (W-x)/a
    assert c < g/P < c*R and b*(W-z)/(W-x-1) < c*(x+1)*P
    return T-z-c*R, P


def root_bracket(key, n, c, bits=72):
    W, x, z, a, b, h, last, s, g = start(key)
    u = x+a+a*(x-1+a)/(s-a)
    lo, hi = (2-s)/(1+z), (2-s)/(1+u)
    if key == "Q":
        lo, hi = Q("0.332550"), Q("0.332551")
    for _ in range(bits):
        mid = (lo+hi)/2
        ratios, _, _, R = history(key, n, mid)
        if ratios[-1]-z > c*R:
            lo = mid
        else:
            hi = mid
    diff0, P0 = check_margins(key, n, lo, c)
    diff1, P1 = check_margins(key, n, hi, c)
    assert diff0 > 0 >= diff1
    if key == "II":
        L = Q(414, 95)
        v = Q(4415, 689)
        assert (u-3)*4 == L and (v-3)/(u-3) == Q(446120, 142623)
        assert L**n < P1 < P0 < 2*L**n
    return lo, hi


# Integer polynomial coefficients are in ascending order.
def trim(f):
    i = len(f)
    while i and not f[i-1]:
        i -= 1
    return tuple(f[:i])


def add(*terms):
    out = [0] * max(len(f) for _, f in terms)
    for c, f in terms:
        for i, t in enumerate(f):
            out[i] += c*t
    return trim(out)


def mul(f, g):
    out = [0]*(len(f)+len(g)-1)
    for i, s in enumerate(f):
        for j, t in enumerate(g):
            out[i+j] += s*t
    return trim(out)


def primitive(f):
    factor = lcm(*(t.denominator for t in f))
    coeff = tuple(int(factor*t) for t in f)
    div = gcd(*coeff)
    return tuple(t//div for t in coeff)


def polynomial(key, n, c):
    """Compute the terminal polynomial in d directly from the cost recurrence.

    s'=a(1-d)(2-s)/(2-s-(1+x)d). At d=1 remove the known
    simultaneous zero of the numerator and denominator if necessary.
    """
    _, x, z, a, _, _, _, s, _ = start(key)
    A, B = (s,), (1,)
    for _ in range(n):
        C = add((2, B), (-1, A))
        A, B = mul((a, -a), C), add((1, C), (-1-x, (0,)+B))
        if sum(A) == sum(B) == 0:
            A = tuple(sum(A[:k]) for k in range(1, len(A)))
            B = tuple(sum(B[:k]) for k in range(1, len(B)))
    C = add((2, B), (-1, A))
    # (t-z) s = c (1-d)(t+1), with t=(2-s)/d - 1.
    f = primitive(add((1, mul(A, add((1, C), (-1-z, (0,)+B)))),
                      (-c, mul(mul(B, C), (1, -1)))))
    # At d=1 the cleared terminal equation vanishes identically when
    # A(1)=0. This is outside the admissible interval.
    if not sum(f):
        f = primitive(tuple(sum(f[:k]) for k in range(1, len(f))))
    return f


def value(f, d):
    result = Q(0)
    for v in reversed(f):
        result = result*d + v
    return result


def residue(f, p):
    return trim([v % p for v in f])


def remainder(f, g, p):
    r = list(f)
    inv = pow(g[-1], -1, p)
    while len(r) >= len(g):
        v = r[-1]*inv % p
        offset = len(r)-len(g)
        for i, u in enumerate(g):
            r[i+offset] = (r[i+offset]-u*v) % p
        while r and r[-1] == 0:
            r.pop()
    return tuple(r)


def irreducible(f, p):
    """Finite-field test by gcd with X^(p^k)-X for k <= deg(f)/2."""
    g = residue(f, p)
    if len(g) != len(f):
        return False
    v = (0, 1)
    for _ in range((len(g)-1)//2):
        base, power, r = v, p, (1,)
        while power:
            if power % 2:
                r = remainder(mul(r, base), g, p)
            base = remainder(mul(base, base), g, p)
            power //= 2
        v = r
        a, b = g, residue(add((1, v), (-1, (0, 1))), p)
        while b:
            a, b = b, remainder(a, b, p)
        if len(a) > 1:
            return False
    return True


def prime_witness(f, limit=500):
    for p in range(2, limit):
        if all(p % k for k in range(2, isqrt(p)+1)) and irreducible(f, p):
            return p
    return None


def check_leading_terms():
    """Use the original Y-matrix, independently of the recurrence in d."""
    _, x, z, a, _, _, _, s0, _ = start("I")
    A, B = (s0,), (1,)
    for m in range(41):
        r, e = (-2)**m, 1+3*m*s0/2
        assert len(A) == len(B) == m+1
        assert A[-1] == r*s0 and B[-1] == r*e
        C = add((2, B), (-1, A))
        bracket = add((1, mul((1, a), C)), (-(1+z)*a, (0,)+B))
        assert len(bracket) == m+2 and bracket[-1] == a*r*((1-z)*e-s0)
        A, B = C, add((1/a, C), (-1, (0,)+A))
        assert len(A) == m+1 and A[-1] == r*(2*e-s0)
        assert len(B) == m+2 and B[-1] == -r*s0
        C = add((2, B), (-1, A))
        A, B = C, add((1/a, C), (-1, (0,)+A))
    print("Case I leading coefficients through n=81 checked")


def rational_examples(n):
    """Case I, choose a rational third value with image degree n+1.

    Bisect directly for cP = 4g/5, then search nearby rational values of c.
    """
    key = "I"
    W, x, z, a, b, _, _, s, g = start(key)
    u = x+a+a*(x-1+a)/(s-a)
    lo, hi = (2-s)/(1+z), (2-s)/(1+u)
    # cP = 4g/5 lies strictly inside the permitted range.
    for _ in range(52+4*n):
        mid = (lo+hi)/2
        ts, _, P, R = history(key, n, mid)
        v = ts[-1]-z
        if v*P/R > 4*g/5:
            lo = mid
        else:
            hi = mid
    ts, _, P, R = history(key, n, mid)
    c0 = (ts[-1]-z)/R
    assert 2*g/3 < c0*P < g
    assert check_margins(key, n, mid, c0)[0] == 0
    # Rational changes of c near c0. Verify existence with a real sign change
    # and irreducibility with one explicit modular reduction.
    base = floor(10**(n+4)*c0)
    for j in range(30):
        c = Q(base+j, 10**(n+4))
        if c <= 0 or not 3*g/4 < c*P < 9*g/10:
            continue
        f = polynomial(key, n, c)
        p = prime_witness(f, 300)
        if p is not None:
            assert len(f) == n+2
            left, right = root_bracket(key, n, c)
            assert value(f, left)*value(f, right) <= 0
            return c, p
    raise AssertionError(f"no witness for n={n}")


def compare_lp(key, n, c, lo, hi):
    from product_threshold import threshold

    W, x, z, a, b, _, _, _, _ = start(key)
    lower = Q(floor(10**10*lo), 10**10)
    upper = Q(ceil(10**10*hi), 10**10)
    good = threshold(W, (x, x+1, z), (a, b, c), lower)
    assert good and len(good[1].after) == n
    assert threshold(W, (x, x+1, z), (a, b, c), upper) is None
    print(f"  history solver: pass {lower}, fail {upper}, continuation {n}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true", help="Run the independent LP checks")
    args = parser.parse_args()
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    check_leading_terms()
    c = Q(1, 294)
    lo, hi = root_bracket("Q", 1, c)
    f = polynomial("Q", 1, c)
    assert f == (1825, -7990, 7524)
    assert 7990**2-4*7524*1825 == 100*89149
    assert 298**2 < 89149 < 299**2 and value(f, lo)*value(f, hi) <= 0
    print(f"Order 4, quadratic bracket {lo} .. {hi}")
    for n in range(1, 9):
        c, p = rational_examples(n)
        print(f"Order 7/2, n={n} c={c} degree={n+1} prime={p}")

    u, v = Q(777, 190), Q(4415, 689)
    L, D = 4*(u-3), Q(65455, 308473)
    assert (u-3)*(v-3) == (1-D)/D
    assert (u-3)+(v-3) == (7-15*D)/(4*D)
    assert (v-u)/(v-Q(201, 40)) < 2
    witnesses = (17, 31, 17, 17, 83, 31, 73, 149, 89, 41, 347, 79,
                 103, 19, 173, 41, 113, 61, 379, 89, 61, 233, 59, 397)
    for n, p in enumerate(witnesses, 1):
        low = 6 + ceil(16704*L**n)
        high = 6 + floor(25056*L**n)
        assert low <= high
        c = Q(36, low-6)
        lo, hi = root_bracket("II", n, c, bits=56+2*n)
        f = polynomial("II", n, c)
        assert len(f) == 2*n+1 and value(f, lo)*value(f, hi) <= 0
        assert all(p % k for k in range(2, isqrt(p)+1)) and irreducible(f, p)
        if n == 1:
            assert f == (80474229199, -605022838303, 1021563415488)
        # Also check the real-root brackets at each right endpoint.
        root_bracket("II", n, Q(36, high-6), bits=56+2*n)
        digits = 14
        assert floor(10**digits*lo) == floor(10**digits*hi)
        print(f"Order 7, n={n} N={low} degree={2*n} prime={p} "
              f"dimension=0.{floor(10**digits*lo):014d}...")
        if args.compare and n <= 3:
            compare_lp("II", n, c, lo, hi)


if __name__ == "__main__":
    main()
