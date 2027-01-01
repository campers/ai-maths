"""Exact controls for the interval and band formulas in PRODUCT_BANDS.md."""
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from product_profiles import History, decide, maxima, pairwise, solve_row


def test_bands():
    count = yes = no = 0
    cases = [(Q(6), 1, 3, 4), (None, 1, 3, 4), (Q(5), 2, 4, Q(9, 2)),
             (Q(11, 10), 1, Q(109999, 100000), Q(219999, 200000))]
    for W, x, y, z in cases:
        xs = x, y, z = tuple(map(Q, (x, y, z)))
        ms = maxima(W, xs)
        A = (y-x)/y
        U = A/ms[0]
        D = ms[1]/A
        assert 1/U+D/(y-1) < y
        for k in (0, 1, 2, 3, 4, 5, 10, 20, 50, 100):
            R = y**k/U + D*(y**k-1)/(y-1)
            for t in ((y**k, (y**k+R)/2, R) if k else (R,)):
                c = 1/t
                values = (A, c*ms[1], c*ms[2])
                History(U, ()).verify(W, xs, values, 0)
                h = (t-y**k)/(R-y**k)
                p = c*(1+h*(1/U-1))
                jumps = []
                for _ in range(k):
                    jumps.append((p, y*p+h*c*ms[1]))
                    p = y*p+h*c*D
                assert p == 1
                for j in (1, 2):
                    History(c, tuple(jumps)).verify(W, xs, values, j)
                count += 1
            if k <= 4:
                for t in ((y**k+R)/2, R, (R+y**(k+1))/2, y**(k+1)):
                    possible = decide(W, xs, (A, ms[1]/t, ms[2]/t)) is not None
                    assert possible == (t >= 1/U and (t <= R or t == y**(k+1)))
                    yes += possible
                    no += not possible
    for k in range(6):
        for t in (3**k, 2*3**k):
            vals = tuple(Q(r*r, s-r) for r, s in zip((2, 4, 5), (8, 4+32*t, 5+75*t)))
            assert (decide(6, (1, 3, 4), vals) is not None) == (t == 3**k and k > 0)
    print(f"Band certificates {count}, grid {yes} accepted and {no} rejected, 12 integer tests")


def interval(W, xs, values, j):
    ms = maxima(W, xs)
    cs = tuple(v/m for v, m in zip(values, ms))
    ps = tuple((1-v)/x for v, x in zip(values, xs))
    c, y, b = cs[j], xs[j], values[j]
    assert c >= ps[j]
    holes = [((ps[i]-b)/y, (values[i]-b)/(y-xs[i])) for i in range(j)]
    holes += [((b-values[i])/(xs[i]-y), cs[i]) for i in range(j+1, len(xs))]
    low, high = (c/W if W else Q(0)), ps[j]
    # The least survivor of an interval minus finitely many open intervals
    # is either its left endpoint or the right endpoint of a hole.
    for p in [low] + [q for _, q in holes]:
        if not low <= p <= high or any(u < p < v for u, v in holes):
            continue
        B = b+y*p
        tail = ((B, Q(1)),) if any(values[i] > B-xs[i]*p for i in range(j)) else ()
        h = History(p or c, (((p, B),) if p else ()) + tail)
        h.verify(W, xs, values, j)
        return h
    return None


def test_intervals():
    rng = Random(191229)
    count = [0, 0]
    equal = two = 0
    for _ in range(2000):
        W = rng.choice([Q(6), Q(6), None, Q(23, 8)])
        options = range(4, 12) if W == Q(23, 8) else range(4, 24)
        xs = tuple(Q(t, 4) for t in sorted(rng.sample(options, rng.randrange(2, 7))))
        ms = maxima(W, xs)
        vals = []
        for i, x in enumerate(xs):
            lo = max(Q(0), 1-x*(1-vals[-1])/xs[i-1]) if i else Q(0)
            hi = ms[i]*vals[-1]/ms[i-1] if i else ms[i]
            candidate = rng.choice((ms[i]/(x+ms[i]), lo+(hi-lo)*Q(rng.randrange(8), 8), hi))
            vals.append(max(lo, min(candidate, hi)))
        assert pairwise(W, xs, vals)
        if vals[0] in (0, 1):
            continue
        lam = xs[0]/(1-vals[0])
        for j, v in enumerate(vals):
            c, p = v/ms[j], (1-v)/xs[j]
            if c < p or c*lam**3 <= 1:
                continue
            actual = interval(W, xs, vals, j)
            expected = any(solve_row(W, xs, vals, j, k) is not None
                           for k in range(4) if k == 0 or c*lam**(k-1) <= 1)
            assert (actual is not None) == expected
            equal += c == p
            two += bool(actual and len(actual.jumps) == 2)
            count[int(expected)] += 1
    print(f"Seed 191229, intervals {sum(count)}, failures {count[0]}, equality {equal}, "
          f"two jumps {two}")


if __name__ == "__main__":
    test_bands()
    test_intervals()
