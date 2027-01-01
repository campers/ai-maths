"""Test the product criterion with exact integers and fractions."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt


@lru_cache(None)
def tau(n):
    assert n > 0
    return 2 * sum(n % d == 0 for d in range(1, isqrt(n) + 1)) - (isqrt(n)**2 == n)


def blocked(z, P, max_d):
    # A single scale, t = 3. Check the closest numerator for every d.
    n, h = z.as_integer_ratio()
    for d in range(1, max_d + 1):
        r = n*d % h
        if min(r, h-r) * (P*d)**3 <= h:
            return True
    return False


def block(P, B, z, sign, high):
    # F=4, 1 <= |m/p| <= 2 and 1/2 <= |z| <= 2.
    # X=20PB and E=2/B^4 suffice, including signed inputs.
    # High test P = h^4, t=3, k=2, delta=1/4, K=5/4.
    # Low test k=3/4, delta=1/4. The lower bound is automatic.
    h = isqrt(isqrt(P))
    assert h**4 == P and P >= 16 and B >= 2
    assert Q(1, 2) <= abs(z) <= 2
    if high:
        assert B >= P and 2*B-1 <= P**2 and B >= 2*h**3
    else:
        assert 2*B-1 <= h**3
    n, l = z.as_integer_ratio()
    no_block = not high or not blocked(z, P, P*h)
    lifts = defaultdict(set)
    codes = set()
    candidates = comparisons = 0
    for p in range(P+1, 2*P+1):
        for j in range(p, 2*p+1):
            candidates += 1
            m = sign*j
            for b in range(B, 2*B):
                comparisons += 1
                # Only the nearest a can pass because 2/b^3 < 1/2.
                t = n*m*b
                a = (2*t+l*p)//(2*l*p)
                if abs(t-a*l*p)*b**3 > 2*l*p:
                    continue
                u, v = p*a, m*b
                assert 0 < abs(u) <= 20*P*B and 0 < abs(v) <= 20*P*B
                assert abs(z-Q(u, v))*B**4 <= 2
                lifts[u, v].add((p, b, m, a))
                codes.add((p, m))
    fractions = {Q(u, v) for u, v in lifts}
    X, E = 20*P*B, Q(2, B**4)
    for (u, v), reps in lifts.items():
        assert len(reps) <= tau(abs(u))*tau(abs(v))
        assert len({(p, b) for p, b, _, _ in reps}) == len(reps)
    for f in fractions:
        c, d = f.as_integer_ratio()
        if no_block:
            assert d*P >= B*h
        residues = {}
        for u, v in lifts:
            det = u*d-v*c
            assert abs(det) <= 2*X*d*E
            assert residues.setdefault(det, v % d) == v % d
        assert len(lifts) <= (1+4*X*d*E)*(1+Q(2*X, d)) <= Q(3*X, d)+12*X*X*E
    return (comparisons, candidates, len(codes), len(lifts), len(fractions), no_block)


def margins():
    # Adapt Marques II, Prop. 10.1 at N=3 to (2,7).
    t, K, c = Q(201, 100), Q(247, 100), Q(41, 100)
    assert 6*c < K and 2 < t and t*(1+K) < 7
    assert c*(7-t)-t == Q(359, 10000)
    assert t*(1+K) == Q(69747, 10000)
    print("Marques example: power savings", K-6*c, c*(7-t)-t, 7-t*(1+K))
    # The second branch simplifies to ((s-4)/s)² for r=2.
    assert Q(7-6, 2*(7-4)) == Q(1, 6)
    assert Q(30-4, 30)**2 == Q(169, 225)
    assert Q(8-6, 2*(8-4)) == Q(8-4, 8)**2 == Q(1, 4)


def run():
    margins()
    totals = [0]*5
    trials = good = nonempty = 0
    # The rational surrogate for sqrt(2) and other slopes probe one
    # scale at a time. No irrationality follows from a finite test.
    cases = [(16, 2, False), (16, 4, False), (16, 16, True),
             (16, 32, True), (16, 64, True), (16, 128, True),
             (81, 8, False), (81, 81, True)]
    for P, B, high in cases:
        for z in [Q(1), Q(1, 2), Q(2), Q(99, 70),
                  Q(P+1, P+2)+Q(1, P**12),
                  Q((P+1)*(B+1), (P+2)*B)-Q(1, P**12)]:
            for sign, slope in [(1, z), (-1, z), (1, -z), (-1, -z)]:
                values = block(P, B, slope, sign, high)
                trials += 1
                good += values[-1]
                nonempty += values[-1] and values[2] > 0
                for i in range(5):
                    totals[i] += values[i]
    assert good and nonempty
    print("blocks, admissible, admissible with hits", trials, good, nonempty)
    print("comparisons, candidates, excluded, pairs, reduced values", *totals)
    # Without the scale requirement b=p gives an exact hit for every
    # p<2P at z=1. Counting once per reduced value would also fail.
    _, candidates, excluded, pairs, values, allowed = block(16, 16, Q(1), 1, True)
    assert not allowed and values == 1 < pairs < excluded
    assert excluded >= candidates-33
    print("inadmissible unit slope: candidates, excluded, pairs, values",
          candidates, excluded, pairs, values)


if __name__ == "__main__":
    run()
