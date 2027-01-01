"""Enclose the two real endpoints of §9 by integer arithmetic on the ratios.

This check starts from G_d, independent of the moving fixed point expansion.
The one-dimensional bisection finds a sign change. Existence and uniqueness
of a geometrically admissible solution are established in the Lean proof.
"""

from fractions import Fraction as Q
from math import floor, log


U, V = Q(777, 190), Q(4415, 689)
D, S = Q(65455, 308473), Q(587, 638)
ELL, RHO = 4*(U-3), (V-3)/(U-3)
L = (V-U)/(V-5)
# Compute from derivatives as in the paper. Lean uses an algebraic identity.
UP = (Q(7, 4)-1/(U-3))/((RHO-1)*D**2)
VP = (1/(V-3)-Q(7, 4))/((1-1/RHO)*D**2)
K = (5-U)*L/((2-S)/D**2+UP)
B0 = UP*K/(U-3)
B1 = K*(VP/(V-5)-(VP+(2-S)/D**2)/(V-U))
OFFSET = 6+36*(1+4/(2-6*D))/(V-5)
SLOPE = 8352*L*ELL*B0*(1-1/RHO)
SHIFT = -1/(RHO-1)-B1/B0


def row(d, n, factor):
    """Return the sign numerator, last two ratios and exact partner N.

    Write T_j = x/y without cancelling common factors. Since the next
    denominator is y times 4a(T_j-3), the product P_n telescopes.
    """
    a, b = d.numerator, d.denominator
    x, y = 689*b-638*a, 638*a
    for _ in range(n):
        assert x > 3*y
        old_x, old_y = x, y
        x, y = (7*b-3*a)*(x-3*y)-4*(b-a)*y, 4*a*(x-3*y)
    # The last cost is s/(by). The equation is (T_n-5)*232*factor*P_n = R.
    s = 2*b*y-a*(x+y)
    assert s > 0
    f, g = factor.numerator, factor.denominator
    den = g*638*a**(n+1)
    sign = 232*f*(x-5*y)*s-den*(s+b*(x-y))
    return sign, (old_x, old_y), (x, y), (6*den+8352*f*y, den)


def enclose(n, factor):
    low, high = (2-S)/6, D
    for _ in range(120+5*n):
        mid = (low+high)/2
        if row(mid, n, factor)[0] > 0:
            low = mid
        else:
            high = mid
    plus, prev, end_hi, upper = row(low, n, factor)
    minus, _, end_lo, lower = row(high, n, factor)
    assert plus > 0 >= minus
    assert prev[0] < 5*prev[1] and 5*end_lo[1] < end_lo[0]
    assert 40*end_hi[0] < 201*end_hi[1]
    lo, hi = Q(*lower), Q(*upper)
    assert 66822 <= lo < hi and hi-lo < Q(1, 10**20)
    assert floor(lo) == floor(hi) < lo
    return lo, hi


def profile(n, factor):
    return 8352*factor*L*(ELL**n+(ELL/RHO)**n*(B1-n*B0))


def rate_bounds(n, partner):
    """Bracket the rate at the rounded integer, using c = 36/(N-6)."""
    def test(d):
        _, prev, last, endpoint = row(d, n, 1)
        x, y = last
        a, b = d.numerator, d.denominator
        s = 2*b*y-a*(x+y)
        num = (partner-6)*(x-5*y)*s-36*y*(s+b*(x-y))
        return num, prev, last, endpoint

    low, high = (2-S)/6, D
    for _ in range(120+5*n):
        mid = (low+high)/2
        if test(mid)[0] > 0:
            low = mid
        else:
            high = mid
    plus, prev, end_hi, upper = test(low)
    minus, _, end_lo, lower = test(high)
    assert plus > 0 >= minus
    assert prev[0] < 5*prev[1] and 5*end_lo[1] < end_lo[0]
    assert 40*end_hi[0] < 201*end_hi[1]
    # The rounded integer has to belong to the maximal-jump interval.
    assert Q(*upper) <= partner <= 6+ELL*(Q(*lower)-6)
    return (D-high)*RHO**n, (D-low)*RHO**n


def check_limits():
    """Use integers for both outer values and three interior values."""
    gamma = log(RHO)/log(ELL)
    print("Rounded integer paths at n = 64. Final column uses floating point for display.")
    for n in (12, 32, 64):
        f0, _ = enclose(n, ELL)
        last = 0
        for factor in (1, 2, 3, 4, ELL):
            lo, hi = enclose(n, factor)
            assert floor(lo) == floor(hi) and lo > floor(lo)
            partner = min(floor(f0), floor(lo)+1)
            assert last < partner
            last = partner
            lower, upper = rate_bounds(n, partner)
            assert 0 < upper-lower < Q(1, 10**20)
            if n == 64:
                scale = partner/ELL**n
                assert abs(scale-8352*factor*L) < Q(1, 10**22)
                assert max(abs(upper-K), abs(lower-K)) < Q(1, 10**27)
                print(f"  a = {str(factor):>6}   N = {partner}   "
                      f"scaled gap {lower*scale**gamma:.9f}")
    assert 1 < RHO < ELL and K > 0


def check():
    assert RHO == Q(446120, 142623) and ELL == Q(414, 95)
    assert SHIFT == Q(23402282949, 9391107671)
    print(f"Common offset {float(OFFSET):.12f}, slope {float(SLOPE):.12f}, "
          f"shift {float(SHIFT):.12f}")
    print(" n      finish error        start error         width error      count error")
    for n in (2, 3, 6, 12, 24, 32, 48, 64):
        f0, f1 = enclose(n, ELL)
        s0, s1 = enclose(n+1, Q(1))
        prediction = SLOPE*(n+SHIFT)*(ELL/RHO)**n
        assert profile(n+1, 1)-profile(n, ELL) == prediction
        d0, d1 = s0-f1-prediction, s1-f0-prediction
        f = f0-profile(n, ELL)-OFFSET
        s = s0-profile(n+1, 1)-OFFSET
        count = floor(s0)-floor(f0)
        assert d0 < s-f < d1 and d1-d0 < Q(1, 10**19)
        assert abs(count-prediction) <= 1+max(abs(d0), abs(d1))
        if n == 32:
            assert count == 20888465953
        if n == 64:
            assert max(abs(f), abs(s), abs(d0), abs(d1)) < Q(1, 10**10)
            # Omitting the common offset fails at each endpoint separately.
            assert abs(f+OFFSET) > 100 and abs(s+OFFSET) > 100
        print(f"{n:2d} {float(f):19.10g} {float(s):19.10g} "
              f"{float((d0+d1)/2):19.10g} {float(count-prediction):16.9g}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled")
    check()
    check_limits()
