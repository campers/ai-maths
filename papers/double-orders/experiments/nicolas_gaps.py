"""Nicolas (5.20)–(5.23) at the same argument and at a common slope."""

from math import exp, floor, log, log1p
from pathlib import Path
import sys

import numpy as np
from flint import acb, acb_series, arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from landau import primes
from landau_distribution import term


def prime_integral(K):
    """Enclose the integral of the prime zeta function from 1 to 2."""
    assert K >= 4
    ctx.prec = 155
    mob = [1]*(K+1)
    for p in primes(K):
        for i in range(p, K+1, p):
            mob[i] *= -1
        for i in range(p*p, K+1, p*p):
            mob[i] = 0

    def deflated(z, analytic):
        # log(z*zeta(1+z)) has a removable singularity at zero.
        f = acb_series([1+z], 1).zeta(deflate=True)[0]
        return (1+z*f).log(analytic=analytic)

    total = 1 + acb.integral(deflated, 0, 1)
    for j in range(2, K+1):
        if mob[j] == 0:
            continue

        def integrand(s, analytic):
            if not (j*s).real > 1:
                return acb("nan")
            return (j*s).zeta().log(analytic=analytic)

        total += mob[j]*acb.integral(integrand, 1, 2)/j
    assert total.imag.contains(0)
    # For j >= 2 and s >= 1 the integral test gives
    # 0 <= log zeta(j*s) <= zeta(j)-1 <= 3*2^(-j).
    return total.real + arb(0, arb(3)/(1 << K))


def normalization(P, mu):
    ctx.prec = 130
    S = -mu+arb(1)/(4*arb(2).log())
    A, B = arb(0), arb(0)
    for p in primes(P):
        L = arb(p).log()
        r = -(1-arb(1)/p).log()
        A += r-arb(1)/p
        B += arb(1)/(p-1)-r
        if p>2:
            S += (1-r/L).log()+(p-1)/(L*p*p)
    # r-c_p <= 3/p^2, |log(1-a)+a| <= a^2 for 0<=a<=1/2,
    # a=r/L<=2/(p log p). The displayed intervals include the tails.
    d = arb(5)/(P*arb(P).log())
    e = arb(2)/P
    prob = (S+arb(0,d)).exp()
    print("no odd switch",P,prob.str(13),"mean gaps",
          (A+arb(0,e)).str(10),(B+arb(0,e)).str(10))
    return prob


def local_gaps():
    worst = 0
    for p in primes(500):
        L = log(p)
        for i in range(199):
            z = (i-30)/13
            a = []
            for power in (1,2):
                b = (z+log(L)-power*log1p(-1/p))/L
                a.append(exp((floor(b)-1)*L-z))
            d = term(p,z)
            x,y = d-a[0],a[1]-d
            assert x > -1.e-12 and y > -1.e-12
            r = p*x+(p-1)*y
            worst = max(worst,min(abs(r),abs(r-L)))
    assert worst < 1.e-10
    print("local checks",199*len(primes(500)),"largest segment residual %.4g"%worst)


def signature(n,p,s):
    # Exact equality requires log n / log p rational, so first check
    # whether n is a power of p.
    m = int(n)
    j = 0
    while m%p == 0:
        j += 1
        m //= p
    # In that case the entire comparison is rational.
    if m == 1:
        a,b = (n-(s-1))*p**s,j*(p-1)**s
        k = 0
        while b*p <= a:
            b *= p
            k += 1
        return k
    L = arb(p).log()
    v = ((arb(p)/(p-1))**s*L*(n-(s-1))/arb(n).log()).log()/L
    assert v.floor().unique_fmpz() is not None
    return int(v.floor().unique_fmpz())


def thresholds(K):
    counts, exact = [], []
    for k in range(3,K+1):
        ctx.prec = k+100
        L = arb(2).log()
        rho = (1<<k)/L
        # Newton approximation, used only to propose the candidate integer.
        x = arb(1<<k)*(k+1)
        for _ in range(16):
            x -= (x-rho*x.log())/(1-rho/x)
        j = x.ceil().unique_fmpz()
        if j is None:
            # k=2^a-a gives the exact solution X=2^(2^a).
            a = next(a for a in range(2,20) if 2**a-a==k)
            j = 1<<(2**a)
            exact.append(k)
        j = int(j)
        def at(n):
            return (signature(n,2,1),signature(n,2,2))
        assert at(j-1)==(k,k+1)
        assert at(j)==(k+1,k+1)
        assert at(j+2)==(k+1,k+2)
        t = at(j+1)
        assert t in ((k+1,k+1),(k+1,k+2))
        counts.append(1+(t[0]==t[1]))
    print(len(counts),"integer windows,",sum(c==2 for c in counts),
          "with two integers, exact lower endpoints",exact)


def brute(limit):
    ctx.prec = 110
    ps = primes(limit)
    for n in (7, 16, 37, 100, 256, 1024, 9973, limit):
        s = 0
        for p in ps:
            if p>n:
                break
            a,b = signature(n,p,1),signature(n,p,2)
            assert a>=1 and a<=b<=a+1
            s += p**(b-1)-p**(a-1)
        print("x",n,"at 2",signature(n,2,1),signature(n,2,2),
              "V-U",s,"scaled %.8f"%(s*log(n)/n))


def switches(M=2**16):
    # The log slopes at the left endpoints are spaced by log 2.
    p = np.array(primes(4000)[1:])
    L,r = np.log(p), -np.log1p(-1/p)
    cutoff = r/L
    counts = []
    values = []
    for start in range(M,2*M,128):
        z = np.arange(start,start+128)[:,None]*log(2)-log(log(2))
        u = ((z+np.log(L)+r)/L)%1
        active = u >= 1-cutoff
        counts.append(active.sum(axis=1))
        values.append((L*np.exp(-u*L)*active).sum(axis=1))
    null = (np.concatenate(counts)==0).mean()
    pred = np.prod(1-cutoff)
    print("odd primes through 4000,",M,"phases",
          "observed zero %.8f predicted %.8f"%(null,pred),
          "mean %.8f predicted %.8f"%(np.mean(values), (1/(p*(p-1))).sum()))
    assert abs(null-pred)<.01 and abs(np.mean(values)-(1/(p*(p-1))).sum())<.004


if __name__ == "__main__":
    mu = prime_integral(135)
    assert prime_integral(100).contains(mu)
    assert mu.rad() < arb("1e-34")
    print("integral", mu.str(33))
    prob = normalization(200000, mu)
    assert normalization(10000, mu).contains(prob)
    assert abs(prob-arb("0.32819")) < arb("0.00000218")
    local_gaps()
    thresholds(1024)
    brute(65536)
    switches()
