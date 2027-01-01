"""Maximal-order log quotient. Verify the local laws and enclose the variance."""

from math import exp, floor, fsum, log, log1p
from pathlib import Path
from sys import path

from flint import arb, arb_series, ctx

path.insert(0, str(Path(__file__).resolve().parent))
from landau import primes


def variance(p):
    h = 1./(p-1)
    r = log1p(h)
    return log(p)*(r-h+h*h)-r*r


def term(p, z):
    L, a = log(p), log(p-1)
    u = (z-a+log(L)) % L
    if u < a:
        return L/(p-1)*exp(-u)
    return L*(1-((p-2)/(p-1))*exp(L-u))


def alternate(p, z):
    # Evaluate the two local maxima on all relevant integers.
    L = log(p)
    lo = floor((z+log(L))/L)-3

    def best(t):
        return max(a*L-exp(a*L-t) for a in range(lo, lo+8))

    return best(z+log1p(1/(p-1)))-best(z)


def enclosure(N=160):
    ctx.prec = 256
    mu = [1]*(N+1)
    for p in primes(N):
        for d in range(p, N+1, p):
            mu[d] *= -1
        for d in range(p*p, N+1, p*p):
            mu[d] = 0
    zeta = {k: arb_series([k, 1], 2).zeta() for k in range(2, N+1)}
    H, S = arb(0), arb(0)
    for a in range(2, N+1):
        H += arb(1)/(a-1)
        for m in range(1, N//a+1):
            vals = zeta[m*a]
            S += mu[m]/arb(a)*(-(a-1)**2 * vals[1]/vals[0]-2*H*vals[0].log()/m)
    # Bound the omitted terms of all products k = a*m > N in absolute value.
    tail = arb(100)*N*N/(1 << N)
    return S+arb(0, tail)


def printed_sums():
    """Certify (5.20)–(5.23) at a non-prime-power cutoff without using floors of floats."""
    ctx.prec = 110
    x = 10**6
    X = arb(x).log()
    totals = [0, 0]
    for p in primes(x):
        L = arb(p).log()
        for s in (1, 2):
            rhs = p**s * (x+1-s) * L
            unit = (p-1)**s * X
            q = p
            while q*p*unit < rhs:
                q *= p
            # Neither endpoint can tie since x is not a power of p.
            assert q*unit < rhs < q*p*unit
            totals[s-1] += q//p
    assert totals == [254159, 326293]
    print("certified U and V", x, *totals)


def audit():
    printed_sums()
    sigma2 = enclosure()
    check = enclosure(120)
    assert check.contains(sigma2)
    assert arb("0.04141112123149") < sigma2 < arb("0.04141112123150")
    ps = primes(10**6)
    partial = fsum(variance(p) for p in ps)
    assert partial < sigma2 < partial+(log(10**6)+2)/999999
    mean = 2*arb.const_euler()-arb(2).log()
    print("mean", mean.str(29), "geometric factor", mean.exp().str(29))
    print("variance", sigma2.str(29), "standard deviation", sigma2.sqrt().str(29))
    print("direct sum", len(ps), partial)
    err, cases = 0., 0
    for p in ps[:100]:
        L, a = log(p), log(p-1)
        z0 = a-log(L)
        assert abs(term(p, z0)-L/(p-1)) < 1.e-13
        assert abs(term(p, z0+a)-L/(p-1)**2) < 1.e-13
        for b in (z0, z0+a, 0., -18., 100., *(j/13 for j in range(300))):
            err = max(err, abs(term(p, b)-alternate(p, b)))
            cases += 1
    assert err < 1.e-12
    print("local comparisons", cases, "largest error %.5g" % err)


def sampling():
    import numpy as np

    # One scalar time shared by every prime. This is a truncated law check only.
    rng = np.random.default_rng(287381)
    z = rng.uniform(1.e7, 2.e7, 60000)
    X = np.zeros(len(z))
    theory = 0.
    ps = primes(2000)
    for p in ps:
        L, a = log(p), log(p-1)
        u = (z-a+log(L)) % L
        points = np.where(u < a, L/(p-1)*np.exp(-u),
                          L*(1-((p-2)/(p-1))*np.exp(L-u)))
        X += points-log1p(1/(p-1))
        theory += variance(p)
    print("single-time sample", len(z), "primes", len(ps),
          "mean %.8g variance %.8g expected %.8g" % (X.mean(), X.var(), theory))
    assert abs(X.mean()) < .005 and abs(X.var()-theory) < .002
    print("observed quantiles", np.quantile(X, [0.01, 0.1, 0.5, 0.9, 0.99]))


if __name__ == "__main__":
    audit()
    sampling()
