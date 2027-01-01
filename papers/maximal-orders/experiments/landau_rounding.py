"""Maximal-order rounding. Test real neighboring primes and signed price changes."""

from math import comb, factorial, log, prod
from pathlib import Path
from sys import path

from flint import fmpz
from mpmath import mp

path.insert(0, str(Path(__file__).resolve().parent))
from landau import cost, dual, maxima, primes


def shift(Z, j):
    # Solves j*b-log(b)=Z by contraction.
    b = mp.mpf(Z)/j
    for _ in range(50):
        b = (Z+mp.log(b))/j
    assert abs(j*b-mp.log(b)-Z) < mp.mpf("1e-90")
    return b


def ladder(Z, J):
    r_max = J//16
    b = [shift(Z, J+i) for i in range(r_max+1)]
    weights = [mp.fsum((-1)**i*comb(r, i)*b[i] for i in range(r+1))
               for r in range(r_max+1)]
    ratios = [float(v*prod(range(J, J+r+1))/(Z*factorial(r)))
              for r, v in enumerate(weights)]
    assert all(.95 < r < 1.05 for r in ratios)
    assert all(0 < u/v < 2*J for u, v in zip(weights, weights[1:]))
    return b, weights


def changes(J, weights, r):
    reserve = mp.exp(-mp.mpf(J)/5)
    signed = [0]*len(weights)
    if r >= 0 and r < reserve:
        return signed
    while r < reserve:
        signed[0] -= 1
        r += weights[0]
    r -= reserve
    for i, a in enumerate(weights):
        n = int(mp.floor(r/a))
        for j in range(i+1):
            signed[j] += n*(-1)**j*comb(i, j)
        r -= a*n
        assert 0 <= r < a
    return signed


def increments(p, j, matrix, rho):
    # Actual exponent of p is verified against both adjacent increments.
    def price(i):
        return (cost(p, p**i, matrix)-cost(p, p**(i-1), matrix))/rho

    profit = mp.log(p)
    assert price(j-1) < profit < price(j+1)
    return price(j), profit


def prime_list(a, n, J):
    delta = 1 if n > 0 else -1
    start = mp.exp(a)
    p = int(mp.ceil(start) if delta == 1 else mp.floor(start))
    for _ in range(abs(n)):
        p += delta
        while not fmpz(p).is_prime():
            p += delta
        assert 0 < delta*(p/start-1) <= mp.exp(-mp.mpf(J)/3)
        yield p


def test(J):
    Z, reserve = J*J, mp.exp(-mp.mpf(J)/5)
    b, weights = ladder(Z, J)
    rho = mp.exp(Z)
    costs, errors, loss, counts = [], [], [], []
    # Signed changes of capacity divided by rho. The full prefix is never stored.
    for target in [0, 1, -1, -mp.sqrt(2)*Z, mp.pi*Z, Z*mp.sqrt(7)/4]:
        shifts = changes(J, weights, target)
        counts.append(sum(map(abs, shifts)))
        chosen = [list(prime_list(a, n, J)) for a, n in zip(b, shifts)]
        assert len({p for ps in chosen for p in ps}) == counts[-1]
        for matrix in (False, True):
            total, got = mp.mpf(0), mp.mpf(0)
            for i, (n, ps) in enumerate(zip(shifts, chosen)):
                sign = 1 if n > 0 else -1
                for p in ps:
                    c, v = increments(p, J+i, matrix, rho)
                    assert 0 < sign*(c-v)
                    total += sign*c
                    got += sign*v
            nominal = mp.fsum(a*n for a, n in zip(b, shifts))
            assert abs(total-nominal) < reserve/10
            assert got <= total <= target
            assert target-got < 2*reserve+weights[-1]
            costs.append(float(target-total))
            loss.append(float(target-got))
            errors.append(float(total-got))
    print("J", J, "last step", mp.nstr(weights[-1], 7), "primes", max(counts),
          "max slack %.8g regret %.8g log loss %.8g" %
          (max(costs), max(errors), max(loss)), flush=True)


def compare(n):
    """Independent relaxation evaluation, one slope per sampled dimension."""
    ps = primes(3*n+10)
    g, G = [maxima(n, b) for b in (False, True)]
    ds = [list(dual(n, b)) for b in (False, True)]
    counts = 0
    for m in range(500, n+1, 13):
        for b in (False, True):
            rate, frac, _ = ds[b][m]
            z = [m*rate, m*rate]
            releases = [0., 0.]
            for p in ps:
                if p > 10 and rate*(p-1) > log(p)+1e-8:
                    break
                for i in (False, True):
                    q = 1
                    while rate*(cost(p, q*p, i)-cost(p, q, i)) <= log(p):
                        q *= p
                    z[i] += log(q)-rate*cost(p, q, i)
                    if q > 1:
                        releases[i] += rate*q/p
            assert abs(z[b]-frac) < 1.e-9
            assert releases[0]-1.e-9 <= z[1]-z[0] <= releases[1]+1.e-9
            assert log(g[m]) <= z[0]+1.e-9 and log(G[m]) <= z[1]+1.e-9
            counts += 1
    print("both fractional prices and signed comparisons", counts)


if __name__ == "__main__":
    mp.dps = 115
    compare(10000)
    for J in [40, 64, 96]:
        test(J)
