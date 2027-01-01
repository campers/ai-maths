"""Two maximal-order problems. Exact costs, finite comparisons and analytic checks."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import groupby
from math import exp, floor, fsum, gcd, isqrt, lcm, log


def primes(bound):
    sieve = bytearray(b"\1")*(bound+1)
    sieve[:2] = b"\0\0"
    for i in range(2, isqrt(bound)+1):
        if sieve[i]:
            sieve[i*i::i] = b"\0" * ((bound-i*i)//i+1)
    return [p for p in range(2, bound+1) if sieve[p]]


def cost(p, q, matrix):
    if q == 1 or (matrix and q == 2):
        return 0
    return q-q//p if matrix else q


def powers(p, cap, matrix):
    q = p
    while (c := cost(p, q, matrix)) <= cap:
        yield c, q
        q *= p


def maxima(cap, matrix):
    # One prime per stage, hence a positive cost uses the previous row.
    row = [1]*(cap+1)
    for p in primes(cap+1):
        if p*p-p <= cap or p == 2:
            values = list(powers(p, cap, matrix))
            prev = row.copy()
            for c, q in values:
                for i in range(c, cap+1):
                    a = prev[i-c]*q
                    if a > row[i]:
                        row[i] = a
        else:
            c = p-int(matrix)
            for i in range(cap, c-1, -1):
                a = row[i-c]*p
                if a > row[i]:
                    row[i] = a
    return row


def dual(cap, matrix):
    """Return slope (1/rho), relaxation and chosen prefix for each capacity."""
    items = []
    for p in primes(3*cap+10):
        old = 0
        for c, q in powers(p, 3*cap+10, matrix):
            items.append((-(log(p)/(c-old) if c > old else float("inf")),
                          p, q, c-old))
            old = c
    n, value = 0, 1
    for neg, p, q, w in sorted(items):
        if not w:
            value *= p
            continue
        for j in range(n, min(n+w, cap+1)):
            yield -neg, log(value)-neg*(j-n), value
        n += w
        value *= p
        if n > cap:
            return
    raise RuntimeError("prefix too short")


def span(values):
    for _, it in groupby(enumerate(values), key=lambda x: x[1]-x[0]):
        a = [n for _, n in it]
        yield a[0], len(a)-1


def tables(n):
    assert n >= 20
    g, G = [maxima(n, b) for b in (False, True)]
    assert g[1:12] == [1, 2, 3, 4, 6, 6, 12, 15, 20, 30, 30]
    assert G[2:13] == [6, 6, 12, 12, 30, 30, 60, 60, 120, 120, 210]
    xs = [i for i in range(2, min(n, 50000)+1) if G[i] > 46*g[i]]
    print("G/g > 46:", list(span(xs)), flush=True)
    if n >= 50000:
        # Nicolas (2000), p.202. Each right entry is an offset.
        expected = [(15108, 0), (15526, 1), (15946, 2), (16376, 3), (16808, 4),
                    (17246, 5), (17688, 6), (18136, 7), (18592, 8), (19052, 9),
                    (19514, 10), (19980, 11), (20458, 12), (20944, 13),
                    (21434, 14), (21932, 8), (22434, 5), (22942, 0)]
        assert list(span(xs)) == expected
    for b, data in [(False, g), (True, G)]:
        ds = list(dual(n, b))
        assert len(ds) == n+1
        err = [u-log(m) for m, (_, u, v) in zip(data, ds)]
        assert min(err) > -1.e-10
        assert all(v <= m for m, (_, u, v) in zip(data, ds))
        assert all(data[i] <= data[i+1] for i in range(n))
        print("matrix", b, "max gap %.9g late max gap %.9g" %
              (max(err[2:]), max(err[n//2:])))
    for d in (20, 100, 500, 1000, 5000, 20000, 50000):
        if d <= n:
            print(d, "G/g %.9g exponent %.9g" % (G[d]/g[d], log(G[d]/g[d])/log(log(d))))
    if n >= 500:
        def ratio(i):
            return Fraction(G[i], g[i])

        low = min(range(n//2, n+1), key=ratio)
        high = max(range(n//2, n+1), key=ratio)
        if n == 50000:
            # Use exact comparisons through rounding to five decimal places.
            assert (low, high) == (27275, 27966)
            assert round(ratio(low), 5) == Fraction(708393, 100000)
            assert round(ratio(high), 5) == Fraction(3931857, 100000)
        print("late min,max", [(i, G[i]/g[i], log(G[i]/g[i])/log(log(i)))
                               for i in (low, high)])


def selberg(B):
    phi, mu = list(range(B+1)), [1]*(B+1)
    for p in primes(B):
        for i in range(p, B+1, p):
            mu[i] *= -1
            phi[i] -= phi[i]//p
        for i in range(p*p, B+1, p*p):
            mu[i] = 0

    def denom(c, g):
        return sum(Fraction(mu[j]**2, phi[j]) for j in range(1, c+1) if gcd(j, g) == 1)

    G = denom(B, 1)
    assert G >= sum(Fraction(1, j) for j in range(1, B+1))
    w = {d: Fraction(mu[d]*d, phi[d])*denom(B//d, d)/G
         for d in range(1, B+1) if mu[d]}
    assert w[1] == 1 and max(map(abs, w.values())) == 1
    for r in range(1, B+1):
        assert sum(w[d]/d for d in w if d % r == 0) == Fraction(mu[r], phi[r])/G
    assert sum(x*y/lcm(d, e) for d, x in w.items() for e, y in w.items()) == 1/G
    return w


def exponent(p, Z, s):
    return (Z+log(log(p))-s*log(1-1/p))/log(p)


def compare_primes():
    ps = primes(2000000)
    for x in (100, 1000, 10000, 100000, 1000000):
        s0 = 0
        for s in (1, 2):
            matrix = s == 2
            rho = (x-int(matrix))/log(x)
            Z = log(rho)
            sums, release = 0, 0
            for p in ps:
                if p > x:
                    break
                a = floor(exponent(p, Z, s))
                q = p**a
                assert a >= 1
                # Independent choice by successive price comparisons.
                z = 1
                while cost(p, z*p, matrix)-cost(p, z, matrix) <= rho*log(p):
                    z *= p
                assert z == q
                sums += q//p
                release += cost(p, q, False)-cost(p, q, True)
            assert sums == release and sums >= s0
            s0 = sums
            print("U" if s == 1 else "V", x, sums,
                  "scaled %.9g" % (sums*log(x)/x/log(log(x))))


def histogram():
    # Count throughout the circle, including after wraparound.
    N = 2**20
    ps = primes(2*N)
    m0, m1, controls, cases = 0., 0., 0, 0
    for k in (10, 15, 20):
        P = 2**k
        L = log(P)
        sub = [p for p in ps if P < p <= 2*P]
        for Z in (37.621, 200., 3299., 100003., 2.**23):
            for s in (1, 2):
                h = [0]*(floor(L)+1)
                tot = 0.
                for p in sub:
                    a = exponent(p, Z, s)
                    f = a-floor(a)
                    h[floor(L*f)] += 1
                    term = log(p)/p/(1-1/p)**s * exp(-log(p)*f)
                    tot += term
                    if Z < 300:
                        assert abs(term/((p**(floor(a)-1))*exp(-Z))-1) < 2.e-12
                assert sum(h) == len(sub)
                assert tot <= 2*L/P*fsum(e*exp(-i) for i, e in enumerate(h))
                controls += tot > 2*L/P*h[0]
                m0, m1 = max(m0, max(h)*L*L/P), max(m1, L*tot)
                cases += 1
    print("arcs", cases, "largest normalized count %.8g sum %.8g" % (m0, m1),
          "first arc alone insufficient", controls)


def arithmetic():
    for B in list(range(1, 40))+[50, 100, 150, 250]:
        selberg(B)
    print("exact sieve checks passed for 43 levels")
    compare_primes()
    histogram()


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--limit", type=int, default=50000)
    opt = cli.parse_args()
    tables(opt.limit)
    arithmetic()
