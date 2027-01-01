"""Decide rational Hausdorff dimension thresholds for finite product lists.

Uses exact linear programming. For the independent feasibility test and the
closed two-row formula see product_profiles.py. The proof of the finite
dimension test is in PRODUCT_RECOVERY.md. Not intended for large instances.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from product_profiles import decide, evaluate, joint, maxima, pairwise, periodic


def linear_minimum(rows, cost):
    """Minimise a bounded affine cost over rows >= 0, variables >= 0.

    Two-phase simplex with Bland's rule. At each exit check the optimum
    against a dual vector, or check a Farkas certificate of infeasibility.
    Each row starts with its constant. The auxiliary variable has index n.
    """
    n = len(cost)-1
    free = [None] + list(range(n+1))  # column zero holds constants
    basic = [n+1+i for i in range(len(rows))]
    tab = [list(map(Q, r)) + [Q(1)] for r in rows]

    def add_scaled(a, b, scale):
        return [x + scale*y if y else x for x, y in zip(a, b, strict=True)]

    def pivot(i, j):
        lead = tab[i]
        old = lead[j]
        lead[j] = -1
        lead = [-v/old if v else Q(0) for v in lead]
        tab[i] = lead
        basic[i], free[j] = free[j], basic[i]
        for k, row in enumerate(tab):
            if k != i and row[j]:
                coeff, row[j] = row[j], Q(0)
                tab[k] = add_scaled(row, lead, coeff)

    def maximise(phase_one):
        if phase_one:
            coefs = [Q(0)] * n + [Q(-1)]
        else:
            coefs = [-q for q in cost[1:]] + [Q(0)]
        coefs.extend([Q(0)]*len(rows))
        obj = [Q(0)] + [coefs[j] for j in free[1:]]
        for k, var in enumerate(basic):
            if coefs[var]:
                obj = add_scaled(obj, tab[k], coefs[var])
        while True:
            choices = [(var, j) for j, var in enumerate(free[1:], 1)
                       if obj[j] > 0 and (phase_one or var != n)]
            if not choices:
                break
            j = min(choices)[1]
            ratios = [(-row[0]/row[j], basic[k], k)
                      for k, row in enumerate(tab) if row[j] < 0]
            if not ratios:
                raise ValueError("Unbounded objective")
            i = min(ratios)[2]
            pivot(i, j)
            coeff, obj[j] = obj[j], Q(0)
            obj = add_scaled(obj, tab[i], coeff)

        # Accumulated multipliers of the original slacks are a dual certificate.
        cert = [(rows[var-n-1], -obj[j]) for j, var in enumerate(free[1:], 1)
                if var > n and obj[j]]
        assert all(v >= 0 for _, v in cert)
        assert all(sum(r[j+1]*v for r, v in cert) <= -coefs[j] for j in range(n))
        assert sum(r[0]*v for r, v in cert) == obj[0]
        if phase_one:
            assert sum(v for _, v in cert) <= 1
        return obj[0]

    if rows:
        i = min(range(len(rows)), key=lambda k: tab[k][0])
        if tab[i][0] < 0:
            pivot(i, n+1)
            if maximise(True) < 0:
                return None
            if n in basic:
                i = basic.index(n)
                assert tab[i][0] == 0
                for j in range(1, len(free)):
                    if tab[i][j]:
                        pivot(i, j)
                        break
                # An identically zero row can leave the auxiliary basic.
    optimum = maximise(False)
    point = [Q(0)]*n
    for i, var in enumerate(basic):
        if var < n:
            point[var] = tab[i][0]
    assert min(point, default=0) >= 0
    assert all(evaluate(r, point) >= 0 for r in rows)
    assert evaluate(cost, point) == cost[0] - optimum
    return tuple(point)


def rate(x, a, T):
    assert a > 0 and T*(1-a) >= x
    return (2 - a*(T-1)/(T-x-a))/(1+T)


def can_return(W, xs, values, d, S):
    """K >= S, using rational arithmetic at the greatest allowed return ratio."""
    T = min(W, (2-S)/d - 1)
    return all(T*(1-a) >= x and rate(x, a, T) >= d
               for x, a in zip(xs, values) if a)


@dataclass(frozen=True)
class Path:
    rho: Q
    before: tuple
    after: tuple
    end: Q
    final_cost: Q

    def check(self, W, xs, values, j, d):
        ms = maxima(W, xs)
        x, a = xs[0], values[0]
        lam = x/(1-a)
        cs = [v/m for v, m in zip(values, ms) if v > 0]
        assert 1 <= self.end <= 1/min(cs)
        assert 0 < self.rho <= cs[j]
        if self.before:
            assert self.before[0][1] >= cs[j]
        h = [m*self.rho for m in ms]
        J = (a*(W-1)/(W-x-a) + W-1)*self.rho/W
        last = self.rho

        def floors(p):
            return all(b >= p*f for b, f in zip(h, values))

        for jumps, target in ((self.before, Q(1)), (self.after, self.end)):
            for p, b in jumps:
                assert last <= p and lam*p <= b <= W*p
                assert floors(p)
                assert J + d*(p+b) <= 2*p
                h = [max(old, b-i*p) for old, i in zip(h, xs)]
                J += b-p
                last = b
            assert last <= target and floors(target)
            if target == 1:
                assert h[j] == values[j]
            last = target
        assert J/self.end == self.final_cost
        assert can_return(W, xs, values, d, self.final_cost)


def solve_path(W, xs, values, j, d, before, after):
    """Final time normalised to one. Variables t=1/Q, reset, jump endpoints."""
    n = 3 + 2*(before+after)
    units = [tuple(Q(i == k) for k in range(n)) for i in range(n)]
    one, t, rho = units[:3]

    def scale(c, r):
        return tuple(c*u for u in r)

    def sub(r, s, c=1):
        return tuple(u-c*v for u, v in zip(r, s))

    ms = maxima(W, xs)
    cs = [v/m for v, m in zip(values, ms) if v > 0]
    x, a = xs[0], values[0]
    lam = x/(1-a)
    rules = [sub(one, t), sub(t, one, min(cs)), sub(scale(cs[j], t), rho)]
    if not after:
        rules.append(sub(t, one))
    clauses = []
    J = scale((a*(W-1)/(W-x-a) + W-1)/W, rho)
    scores = [[scale(m, rho)] for m in ms]

    def floors(p):
        # The retained jumps are records at x, even after the prefix change.
        rules.append(sub(scores[0][-1], p, a))
        for v, terms in zip(values[1:], scores[1:]):
            if v > 0:
                options = tuple(sub(line, p, v) for line in terms)
                if len(options) == 1:
                    rules.append(options[0])
                else:
                    clauses.append(options)

    last = rho
    for k in range(before+after+1):
        if k == before:
            rules.append(sub(t, last))
            floors(t)
            last = t
        if k == before+after:
            break
        p, b = units[3+2*k:5+2*k]
        rules.extend((sub(p, last), sub(b, p, lam), sub(scale(W, p), b),
                      sub(sub(scale(2-d, p), b, d), J)))
        if not k and before:
            rules.append(sub(b, t, cs[j]))
        floors(p)
        J = sub(J, sub(p, b))
        for i, r in enumerate(xs):
            scores[i].append(sub(b, p, r))
        if k < before:
            rules.append(sub(scale(values[j], t), scores[j][-1]))
        last = b
    rules.append(sub(one, last))
    floors(one)

    def search(rows):
        best = linear_minimum(rows, J)
        if best is None or not can_return(W, xs, values, d, evaluate(J, best)):
            return None
        for options in clauses:
            if not any(evaluate(r, best) >= 0 for r in options):
                for r in options:
                    answer = search(rows + [r])
                    if answer is not None:
                        return answer
                return None
        return best

    point = search(rules)
    if point is None:
        return None
    stop = 1/point[0]
    jumps = tuple((p*stop, b*stop) for p, b in zip(point[2::2], point[3::2]))
    result = Path(point[1]*stop, jumps[:before], jumps[before:], stop, evaluate(J, point))
    result.check(W, xs, values, j, d)
    return result


def threshold(W, xs, values, d, *, stop_at_visit=False):
    """Return per-positive-row paths or None if the dimension is below d.

    The stop_at_visit control is deliberately incomplete. It tests whether
    forcing the return to begin immediately can discard a feasible path.
    """
    W, d = Q(W), Q(d)
    xs, values = tuple(map(Q, xs)), tuple(map(Q, values))
    if d <= 0 or W <= 1 or not xs or len(xs) != len(values):
        raise ValueError("Require W > 1, d > 0 and a nonempty list")
    if xs[0] < 1 or xs[-1] >= W or any(x >= y for x, y in zip(xs, xs[1:])):
        raise ValueError("Require increasing arguments in [1,W)")
    if not pairwise(W, xs, values):
        return None
    if not values[0]:
        return {} if d <= 2/(1+W) else None
    z = next((x for x, a in zip(xs, values) if not a), W)
    if any(rate(x, a, T) < d for x, a in zip(xs, values) if a for T in (W, z)):
        return None
    cs = [a/m for a, m in zip(values, maxima(W, xs)) if a]
    lam = xs[0]/(1-values[0])
    max_after = 0
    if not stop_at_visit and not can_return(W, xs, values, d, 1):
        while min(cs)*lam**(max_after+1) <= 1:
            max_after += 1
    paths = {}
    for j, c in enumerate(cs):
        count = 0
        while count == 0 or c*lam**(count-1) <= 1:
            for extra in range(max_after+1):
                answer = solve_path(W, xs, values, j, d, count, extra)
                if answer is not None:
                    paths[j] = answer
                    break
            if j in paths:
                break
            count += 1
        if j not in paths:
            return None
    return paths


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--order", type=Q, help="Finite ordinary exponent w > 2")
    cli.add_argument("--cutoff", action="append", default=[], metavar="R=S")
    cli.add_argument("--at-least", type=Q, metavar="D", help="Positive rational dimension")
    args = cli.parse_args()
    if args.order is None and not args.cutoff and args.at_least is None:
        tests()
        return
    if not (args.order and args.cutoff and args.at_least):
        cli.error("Supply --order, --cutoff and --at-least")
    try:
        rows = []
        for spec in args.cutoff:
            start, end = spec.split("=")
            r = Q(start)
            if end != "inf" and Q(end) <= r:
                cli.error("A finite last partner must exceed the first exponent")
            rows.append((r-1, Q(0) if end == "inf" else r*r/(Q(end)-r)))
        xs, values = zip(*sorted(rows))
        W, d = args.order-1, args.at_least
        if decide(W, xs, values) is None:
            print("Infeasible list")
            return
        answer = threshold(W, xs, values, d)
    except (ValueError, ZeroDivisionError) as exc:
        cli.error(str(exc))
    if answer is None:
        print(f"Dimension < {d}")
        return
    print(f"Dimension >= {d}")
    for j, path in answer.items():
        show = lambda js: " ".join(f"[{p},{b}]" for p, b in js) or "none"
        print(f"r={1+xs[j]} reset {path.rho}, before {show(path.before)}, "
              f"after {show(path.after)}, end {path.end}, cost {path.final_cost}")


def tests():
    # Finiteness, degenerate constraints and a contradictory affine system.
    assert linear_minimum([(0, 1), (1, -1)], (0, 1)) == (0,)
    assert linear_minimum([(-1, 1), (1, -1)], (1, -1)) == (1,)
    assert linear_minimum([(-1, 1), (0, -1)], (0, 0)) is None
    assert linear_minimum([(-1, 0)], (0, 1)) is None
    assert linear_minimum([(-1, 1, 1), (1, -1, -1)], (0, 2, 1)) == (0, 1)
    assert threshold(3, [1], [0], Q(1, 2)) == {}
    assert threshold(3, [1], [0], Q(51, 100)) is None
    assert threshold(6, [1, 2, 3], [Q(5, 9), Q(1, 3), Q(2, 9)], Q(1, 100)) is None

    # The threshold algorithm does not invoke the closed two-row formula.
    grid = set()
    for W in map(Q, range(3, 11)):
        for x, y in combinations(map(Q, range(1, int(W))), 2):
            for f in [Q(k, 8) for k in range(1, 9)]:
                a = f*(W-x)/W
                minimum = max(Q(0), 1-y*(1-a)/x)
                maximum = a*(W-y)/(W-x)
                for b in {minimum, (minimum+maximum)/2, maximum}:
                    if x/(1-a) < Q(3, 2) or (b > 0 and b*W/(W-y) < Q(1, 5)):
                        continue
                    grid.add((W, x, y, a, b))
    strict = 0
    for W, x, y, a, b in sorted(grid):
        d = joint(W, x, y, a, b)[0]
        strict += (d < rate(x, a, W))
        assert threshold(W, (x, y), (a, b), d) is not None, (W, x, y, a, b, d)
        assert threshold(W, (x, y), (a, b), d+Q(1, 10**8)) is None
    print(f"Two-row thresholds: {len(grid)} exact equalities accepted and "
          f"all rejected 10^-8 higher, {strict} strict losses")

    seed = 20261229
    rng = Random(seed)
    tested = 0
    xs = (Q(1), Q(2), Q(3))
    for _ in range(400):
        W = rng.randrange(4, 8)
        jumps = [(W, W+rng.randrange(3))]
        for _ in range(rng.randrange(1, 4)):
            T = rng.randrange(2, W+1)
            jumps.append((T, T+rng.randrange(2)))
        floors = periodic(xs, jumps)
        if floors[0] < Q(1, 3) or any(b < m/8 for b, m in zip(floors, maxima(W, xs))):
            continue
        # Exact fixed point of one full period of the cost recurrence.
        S, multiplier = Q(0), Q(1)
        for T, L in jumps:
            S, multiplier = (S+T-1)/L, multiplier/L
        initial = S = S/(1-multiplier)
        d = Q(1)
        for T, L in jumps:
            d = min(d, (2-S)/(1+T))
            S = (S+T-1)/L
        assert S == initial
        assert threshold(W, xs, floors, d) is not None, (W, jumps, floors, d)
        tested += 1
    print(f"Three-row periodic lower bounds: {tested} accepted, seed {seed}")

    xs, values = (1, 2, Q(20, 7)), (Q(1, 2), Q(1, 8), Q(1, 294))
    lo, hi = Q("0.332550"), Q("0.332551")
    poly = lambda d: 7524*d*d - 7990*d + 1825
    assert poly(lo) > 0 > poly(hi)
    assert all(joint(3, xs[i], xs[j], values[i], values[j])[0] >= Q(1, 3)
               for i, j in combinations(range(3), 2))
    paths = threshold(3, xs, values, lo)
    assert paths and len(paths[1].after) == 1
    assert threshold(3, xs, values, lo, stop_at_visit=True) is None
    assert threshold(3, xs, values, hi) is None
    print("Three rational rows: accept 0.332550, reject 0.332551, "
          "reject 0.332550 with the continuation forbidden")


if __name__ == "__main__":
    main()
