"""Exact decisions for prescribed product cutoffs and dimension checks.

Python 3.11+, standard library. The arguments in PRODUCT_LISTS.md prove the
decision criterion. The independent arithmetic here checks concrete instances.
All variables and comparisons in the decision and dimension tests are rational.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, gcd, lcm
from random import Random


def linear_solution(rows, n):
    """Solve affine rows >= 0 by elimination, then recover a rational point.

    A row is (constant, coefficient of x_1, ..., coefficient of x_n).
    Eliminate the variable with fewest opposing pairs. Normalise parallel
    rows and retain only the strongest one. No external solver is used.
    """
    clean = {}
    for row in rows:
        scale = lcm(*(r.denominator for r in row))
        raw = tuple(int(r * scale) for r in row)
        divisor = gcd(*raw[1:])
        if not divisor:
            if raw[0] < 0:
                return None
            continue
        direction = tuple(c // divisor for c in raw[1:])
        old = clean.get(direction)
        if old is None or raw[0] * old[0] < old[1] * divisor:
            clean[direction] = divisor, raw[0], raw

    if not clean:
        return (Q(0),) * n
    rules = [entry[2] for entry in clean.values()]

    def cost(j):
        return sum(r[j] > 0 for r in rules) * sum(r[j] < 0 for r in rules)

    i = min(range(1, n + 1), key=cost)

    def drop(row):
        return row[:i] + row[i + 1:]

    lower = [r for r in rules if r[i] > 0]
    upper = [r for r in rules if r[i] < 0]
    projected = [drop(r) for r in rules if r[i] == 0]
    for low in lower:
        for high in upper:
            projected.append(tuple(a * low[i] - b * high[i]
                                   for a, b in zip(drop(high), drop(low))))
    point = linear_solution(projected, n - 1)
    if point is None:
        return None

    def boundary(row):
        return -evaluate(drop(row), point) / Q(row[i])

    value = (max(map(boundary, lower)) if lower
             else min(map(boundary, upper)) if upper else Q(0))
    result = point[:i - 1] + (value,) + point[i - 1:]
    assert all(evaluate(row, result) >= 0 for row in rules)
    return result


def evaluate(row, point):
    return row[0] + sum(v * c for v, c in zip(point, row[1:], strict=True))


def alternatives(rules, clauses):
    """A violated disjunction must hold on at least one of its closed pieces."""
    point = linear_solution(rules, len(rules[0]) - 1)
    if point is None:
        return None
    for options in clauses:
        if not any(evaluate(row, point) >= 0 for row in options):
            for row in options:
                answer = alternatives(rules + [row], clauses)
                if answer is not None:
                    return answer
            return None
    return point


@dataclass(frozen=True)
class History:
    reset: Q
    jumps: tuple

    def verify(self, W, xs, values, j):
        caps = maxima(W, xs)
        c = values[j] / caps[j]
        lam = xs[0] / (1 - values[0])
        assert 0 < self.reset <= c
        height = [self.reset * cap for cap in caps]
        start = self.reset
        if self.jumps:
            assert c <= self.jumps[0][1] and c * lam ** (len(self.jumps) - 1) <= 1
        for p, b in self.jumps:
            assert start <= p < b <= 1 and lam * p <= b
            assert W is None or b <= W * p
            assert all(h >= p * a for h, a in zip(height, values))
            height = [max(h, b - p * x) for h, x in zip(height, xs)]
            start = b
        assert all(h >= a for h, a in zip(height, values))
        assert height[j] == values[j]


def maxima(W, xs):
    return tuple(Q(1) if W is None else 1 - x / W for x in xs)


def pairwise(W, xs, values):
    caps = maxima(W, xs)
    return all(0 <= a <= m for a, m in zip(values, caps)) and all(
        values[j] * caps[i] <= values[i] * caps[j]
        and (1 - values[j]) * xs[i] <= (1 - values[i]) * xs[j]
        for i, j in combinations(range(len(xs)), 2))


def solve_row(W, xs, values, j, count):
    """Variables are rho followed by the successive start and end pairs."""
    caps = maxima(W, xs)
    c = values[j] / caps[j]
    lam = xs[0] / (1 - values[0])
    n = 2 + 2 * count
    # Index zero of each vector represents the constant 1.
    units = [tuple(Q(i == k) for k in range(n)) for i in range(n)]
    one, rho = units[:2]

    def diff(u, v, factor=1):
        return tuple(x - y * factor for x, y in zip(u, v))

    rules = [rho, diff(tuple(c * v for v in one), rho)]
    clauses = []
    expressions = [[tuple(m * v for v in rho)] for m in caps]

    def floor(at):
        for a, expr in zip(values, expressions):
            if a > 0:
                options = tuple(diff(e, at, a) for e in expr)
                if len(options) == 1:
                    rules.append(options[0])
                else:
                    clauses.append(options)

    last = rho
    for k in range(count):
        p, b = units[2 + 2*k:4 + 2*k]
        rules.extend([diff(p, last), diff(b, p, lam), diff(one, b)])
        if not k:
            rules.append(diff(b, one, c))
        if W is not None:
            rules.append(diff(tuple(W * v for v in p), b))
        floor(p)
        for i, x in enumerate(xs):
            expressions[i].append(diff(b, p, x))
        rules.append(diff(tuple(values[j] * v for v in one), expressions[j][-1]))
        last = b
    floor(one)
    point = alternatives(rules, clauses)
    if point is None:
        return None
    jumps = tuple(zip(point[1::2], point[2::2]))
    # Closing rho > 0 during elimination is exact. Raise rho to the maximal
    # allowed value. An initial jump from 0 can only occur at infinite W and
    # ends at c, giving precisely a reset at c (C1248).
    start = min(c, jumps[0][0]) if jumps else c
    if not start:
        assert W is None and jumps[0][1] == c
        start, jumps = c, jumps[1:]
    witness = History(start, jumps)
    witness.verify(W, xs, values, j)
    return witness


def decide(W, xs, values):
    """Return certificates indexed by positive rows, or None if impossible.

    W = ordinary exponent minus one, or None at infinity.
    xs are the prescribed first exponents minus one, in increasing order.
    """
    xs, values = tuple(map(Q, xs)), tuple(map(Q, values))
    W = None if W is None else Q(W)
    if (not xs or len(xs) != len(values) or xs[0] < 1
            or any(x >= y for x, y in zip(xs, xs[1:]))
            or (W is not None and xs[-1] >= W)):
        raise ValueError("Require 1 <= x_1 < ... < x_m < W")
    if not pairwise(W, xs, values):
        return None
    if values[0] in (0, 1):
        assert all(v == values[0] for v in values)
        return {}
    lam = xs[0] / (1 - values[0])
    answers = {}
    for j, (a, cap) in enumerate(zip(values, maxima(W, xs))):
        if a <= 0:
            break
        count = 0
        while count == 0 or (a / cap) * lam ** (count - 1) <= 1:
            witness = solve_row(W, xs, values, j, count)
            if witness is not None:
                answers[j] = witness
                break
            count += 1
        else:
            return None
    return answers


def joint(W, x, y, a, b):
    """C1251. Sum the final geometric progression exactly."""
    W, x, y, a, b = map(Q, (W, x, y, a, b))
    if not (1 <= x < y < W and pairwise(W, (x, y), (a, b))):
        raise ValueError("Infeasible two-value data")
    if not a:
        return 2 / (1+W), Q(1), None, ()
    t = x + a * (y-x) / (a-b)
    r = a / (W-x)
    c, total = Q(1), Q(0)
    jumps = []
    if not b:
        total = a / (y-x-a)
    else:
        while True:
            new = max(r * c, (a*c-b) / (y-x))
            if new == r * c:
                total += new / (1-r)
                break
            jumps.append(x + a*c/new)
            total += new
            c = new
    G = a + (x-1+a) * total
    tau = x+a + a*(x-1+a) / (G-a)

    def h(v):
        return a * (v-1) / (v-x-a)

    def dimension(v):
        return (2 - h(v)) / (1+v)

    assert max(x/(1-a), y) <= t <= tau <= W
    assert h(tau) == G and h(W) <= G <= h(t)
    if b:
        assert jumps == sorted(jumps)
        cost = h(W)
        heights = [a, r * (W-y)]
        for v in reversed(jumps):
            ell = (v-x) / a
            assert v <= ell
            assert (2-cost) / (1+v) >= min(dimension(W), dimension(tau))
            cost = (cost+v-1) / ell
            heights = [max(f, v-z) / ell for f, z in zip(heights, (x, y))]
            assert heights[0] == a and heights[1] >= b
        assert cost == G and heights == [a, b]
    return min(dimension(W), dimension(tau)), 1-h(W)/2, tau, tuple(jumps)


def periodic(xs, jumps):
    """The first period gives the exact periodic state of the max recurrence."""
    heights = [Q(0)] * len(xs)
    floors = [Q(1)] * len(xs)
    for turn in range(2):
        for v, ell in jumps:
            heights = [max(f, Q(v)-x) / ell for x, f in zip(xs, heights)]
            if turn:
                floors = list(map(min, floors, heights))
        if turn == 0:
            last = heights
        else:
            assert last == heights
    return tuple(floors)


def obstruction(n, integers):
    """C1254. Construct a minimal impossible list, with one witness per hole."""
    if integers:
        w = factorial(4 * n)
        W, x, y = map(Q, (w - 1, w // 3 - n - 1, w // 2 - 2 * n))
        A, a = (1 + x) / (y + n - 1), Q(1, 2)
        zs = tuple(2 * y + i - 1 for i in range(n + 1))
        caps = maxima(W, zs)
        ts = tuple(Q(1, 2) / (r-y+m) for r, m in zip(zs, caps))
        zs = zs[1:]
        bs = tuple(c * m for c, m in zip(ts, caps[1:]))
        witnesses = tuple(Q(1, 2) / (r-y) for r in zs)
    else:
        W, x, y, A, a = Q(6), Q(1), Q(2), Q(7, 10), Q(1, 2)
        d = Q(1, 20*n)
        secants = tuple(Q(1, 4) - i*d - d/8 for i in range(1, n+1))
        ratios = tuple(q + d + d/4 for q in secants)
        zs = tuple(y + (a - (1-y/W)*c)/(q-c/W)
                   for q, c in zip(secants, ratios))
        bs = tuple(c * (1-r/W) for c, r in zip(ratios, zs))
        witnesses = tuple((c + q)/2 for c, q in zip(ratios, secants))

    xs, values = (x, y) + zs, (A, a) + bs
    if integers:
        assert all(r.denominator == (1+r+(1+r)**2/b).denominator == 1
                   for r, b in zip(xs, values))
    assert all(s < t for s, t in zip(xs, xs[1:])) and xs[-1] < W
    assert pairwise(W, xs, values)
    cs = tuple(b/m for b, m in zip(values, maxima(W, xs)))
    assert cs[0] > cs[1] > (1-A)/x
    lo, hi = (A-a)/(y-x), (1-a)/y
    holes = [((a-b)/(r-y), c) for r, b, c in zip(zs, bs, cs[2:])]
    assert holes[-1][0] < lo <= hi < holes[0][1]
    assert all(q1 < q0 < c1 < c0
               for (q0, c0), (q1, c1) in zip(holes, holes[1:]))
    for j, (r, b, c) in enumerate(zip(xs, values, cs)):
        if j == 1:
            continue
        s = min(c, (1-b)/r)
        h = History(c, ()) if j == 0 else History(s, ((s, b+r*s),))
        h.verify(W, xs, values, j)
    History(cs[1], ()).verify(W, xs[1:], values[1:], 0)
    for i, p in enumerate(witnesses):
        assert lo <= p <= hi
        assert [k for k, (q, c) in enumerate(holes) if q < p < c] == [i]
        History(p, ((p, a+y*p),)).verify(
            W, xs[:i+2]+xs[i+3:], values[:i+2]+values[i+3:], 1)
    return W, xs, values


def minimal_checks():
    trials = [(Q(6), tuple(map(Q, (1, 2, 3, 4))),
               (Q(2, 3), Q(9, 20), Q(2, 9), Q(1, 12)))]
    for integer in (False, True):
        trials += [obstruction(n, integer) for n in range(1, 7)]
        obstruction(50, integer)
    count = 0
    for W, xs, values in trials:
        assert decide(W, xs, values) is None
        for j in range(len(xs)):
            assert decide(W, xs[:j]+xs[j+1:], values[:j]+values[j+1:]) is not None
            count += 1
    print(f"Minimal obstructions: {len(trials)} rejected, all {count} deletions "
          "accepted, explicit witnesses checked up to 52 rows")


def run_tests():
    minimal_checks()
    seed = 20261229
    rng = Random(seed)
    xs = tuple(map(Q, (1, 2, 3)))
    a, b, c = Q(3, 4), Q(1, 2), Q(3, 8)
    values = (a, b, c)
    for i, j in combinations(range(3), 2):
        assert decide(6, (xs[i], xs[j]), (values[i], values[j])) is not None
    assert decide(6, xs, values) is None
    assert b * 2 < a+c and c > 1-a
    print("Order 7, cutoffs 22/3, 21, 140/3: all pairs feasible, triple infeasible")

    # The chord restriction alone does not decide every triple.
    hard = (Q(5, 9), Q(1, 3), Q(2, 9))
    assert pairwise(Q(6), xs, hard)
    assert hard[2] * 6 == 3*(1-hard[0]) and 2*hard[1] < hard[0]+hard[2]
    assert decide(6, xs, hard) is None
    # A corner exactly at the local concavity threshold.
    corner = periodic(xs, ((6, 6), (2, 2)))
    assert corner == (Q(1, 2), Q(1, 3), Q(1, 4))
    assert decide(6, xs, corner) is not None
    assert decide(None, xs, (1, 1, 1)) == {}
    assert decide(None, xs, (0, 0, 0)) == {}
    assert decide(None, xs, (a, a, a)) is not None
    assert decide(None, xs, (a, b, c)) is None
    assert decide(6, xs, (Q(1, 2), 0, 0)) is not None
    assert decide(6, xs, (Q(3, 4), 0, 0)) is None

    # Hold the order-two cutoff at seven and scan the order-three cutoff.
    for k in range(256, 306):
        u = Q(k, 16)
        trial = decide(6, (1, 2), (Q(4, 5), 9/(u-3)))
        assert (trial is not None) == (Q(273, 16) <= u <= 18)
    print("Order 7, first cutoff 7: 50 probes verify [273/16, 18] on the grid")

    assert joint(4, 2, 3, Q(3, 7), Q(1, 6))[:3] == (Q(23, 99), Q(13, 22), Q(26, 7))
    assert joint(7, 4, 5, Q(1, 3), Q(1, 6))[0] == Q(75, 512)
    print("Joint dimensions 23/99 and 75/512, both strictly below the first cap")

    losses = cases = 0
    for W in map(Q, range(3, 12)):
        for x, y in combinations(map(Q, range(1, int(W))), 2):
            for i in range(1, 9):
                a = Q(i, 8) * (W-x) / W
                lower = max(Q(0), 1 - y*(1-a)/x)
                upper = a*(W-y)/(W-x)
                for j in range(9):
                    b = lower + Q(j, 8)*(upper-lower)
                    dh, dp, _, _ = joint(W, x, y, a, b)
                    assert dh <= 2*dp/(1+W)
                    losses += (dh < 2*dp/(1+W))
                    cases += 1
    print(f"Rational dimension grid: {cases} inputs, {losses} strict losses")

    lengths = []
    tried = set()
    for _ in range(120):
        W = rng.randrange(4, 9)
        jumps = [(W, W + rng.randrange(4))]
        for _ in range(rng.randrange(1, 6)):
            v = rng.randrange(2, W+1)
            jumps.append((v, v+rng.randrange(4)))
        vals = periodic(xs, jumps)
        if (W, vals) in tried:
            continue
        tried.add((W, vals))
        witness = decide(W, xs, vals)
        assert witness is not None, (W, vals, jumps)
        lengths.extend(len(w.jumps) for w in witness.values())
    print(f"Periodic positive controls: {len(tried)} lists, {len(lengths)} histories, "
          f"max {max(lengths)} jumps, seed {seed}")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--order", help="Ordinary exponent w > 2, rational or inf")
    cli.add_argument("--cutoff", action="append", default=[], metavar="R=S",
                     help="Last partner S for first exponent R < w, S may be inf")
    args = cli.parse_args()
    if not args.order and not args.cutoff:
        run_tests()
        return
    if not (args.order and args.cutoff):
        cli.error("Supply --order and at least one --cutoff")
    try:
        W = None if args.order == "inf" else Q(args.order)-1
        rows = []
        for spec in args.cutoff:
            r0, s0 = spec.split("=")
            r = Q(r0)
            if s0 != "inf" and Q(s0) <= r:
                cli.error("A finite last partner must exceed the first exponent")
            rows.append((r-1, Q(0) if s0 == "inf" else r*r/(Q(s0)-r)))
        xs, values = zip(*sorted(rows))
        histories = decide(W, xs, values)
    except (ValueError, ZeroDivisionError) as exc:
        cli.error(str(exc))
    print("Uniform values:", ", ".join(map(str, values)))
    print("Infeasible" if histories is None else "Feasible")
    if histories is None:
        return
    for j, h in histories.items():
        jumps = " ".join(f"[{p},{b}]" for p, b in h.jumps)
        print(f"r={1+xs[j]} reset at {h.reset}, jumps {jumps or 'none'}")
    if len(rows) == 2 and W is not None:
        dh, dp, _, _ = joint(W, *xs, *values)
        print(f"Dimensions from C1251: Hausdorff {dh}, packing {dp}")


if __name__ == "__main__":
    main()
