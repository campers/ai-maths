"""Exact equal-dimension comparisons and checks on prime exponents."""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from math import exp, gcd, log, log1p, prod, sqrt
from pathlib import Path
from statistics import median
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from landau import primes, powers, maxima, span


def relevant(cap):
    # If p > 17 and p^2-p > cap, p can occur at most once. Two missing
    # primes in (p/4,p/2) could replace p at less cost and greater value.
    ps = primes(cap+1)
    sums = [0]
    last = 17
    for p in ps:
        sums.append(sums[-1]+p-1)
        if p <= 17 or p*p-p <= cap:
            last = p
        else:
            lo = bisect_right(ps,p//4)
            hi = bisect_left(ps,(p+1)//2)
            # Minimum cost of all but one drops the largest available prime.
            if hi<=lo or sums[hi-1]-sums[lo] <= cap:
                last = p
    return ps[:bisect_right(ps,last)]


def exact(cap,ps,mat):
    row = [1]*(cap+1)
    for p in ps:
        if p*p-p <= cap or p == 2:
            prev = row.copy()
            for c,q in powers(p,cap,mat):
                for i in range(c,cap+1):
                    value = prev[i-c]*q
                    if value > row[i]:
                        row[i] = value
        else:
            c = p-int(mat)
            for i in range(cap,c-1,-1):
                value = row[i-c]*p
                if value > row[i]:
                    row[i] = value
    return row


def split(t,ps):
    ans = []
    v = t
    for p in ps:
        if p*p>v:
            break
        while v%p == 0:
            ans.append(p)
            v //= p
    if v>1:
        ans.append(v)
    assert prod(ans) == t
    return tuple(ans)


def differences(g,G,n):
    # A scale diagnostic. The proof uses a small, unspecified k and no onset.
    z = log(n)/2
    for t in (0.25,0.5,1.,2.):
        k = t*sqrt(z)
        run = []
        for i in range(n//2+1,int(.98*n)+1):
            j = int(i*exp(exp(-1.5*k)))
            if i<j<=n:
                x,y = G[j]*g[i],G[i]*g[j]
                run.append(log1p((x-y)/y)/(log(j/i)*log(log(i))))
        if run:
            print('step control',n,t,len(run),'negative, zero, median',
                  round(sum(x<0 for x in run)/len(run),6),
                  round(run.count(0.)/len(run),6),round(median(run),6))


def examine(cap):
    ps = relevant(cap)
    g,G = [exact(cap,ps,i) for i in (False,True)]
    small = min(cap,8192)
    for i,row in enumerate((g,G)):
        assert maxima(small,i) == row[:small+1]
        assert all(a<=b for a,b in zip(row,row[1:]))
    print('control through',small,'cutoff',ps[-1],flush=True)
    div, ab, rare = [], {}, {}
    for n in range(2,cap+1):
        d = gcd(G[n],g[n])
        a,b = split(G[n]//d,ps),split(g[n]//d,ps)
        ab[n] = (a,b)
        if not b:
            div.append(n)
        flags = (2 in b,a.count(2)>2,
                 any(a.count(p)>1 for p in a if p!=2),len(set(b))!=len(b))
        for k,bad in zip(('negative_two','eight','odd_square','den_square'),flags):
            if bad:
                rare[k] = (n,a,b)
    print('last exceptions to eventual restrictions',rare)
    print('last divisible runs (start,offset,multiplier)',
          [(n,r,G[n]//g[n]) for n,r in list(span(div))[-5:]])
    print('N, count, late, median #primes, median log(b)/log(n), median log(gcd)/log(g), factors at N')
    for m in sorted({m for m in (100,1000,10000,50000,100000,cap) if m<=cap}):
        late = range(m//2+1,m+1)
        fields = [len(set(ab[n][0]+ab[n][1]))/sqrt(log(n)) for n in late]
        print(m,bisect_right(div,m),bisect_right(div,m)-bisect_right(div,m//2),
              median(len(set(ab[n][0]+ab[n][1])) for n in late),
              round(median(log(prod(ab[n][1]))/log(n) for n in late),6),
              round(median(log(gcd(g[n],G[n]))/log(g[n]) for n in late),6),
              ab[m], 'median normalized count',round(median(fields),5))
    for m in sorted({m for m in (10000,100000,cap) if m<=cap}):
        differences(g,G,m)
    if cap>=200000:
        assert bisect_right(div,200000) == 7680
        assert ab[199659][0] == (2,3,3,1637,1663)
        assert ab[199995][1] == (2,29,1621)
    if cap>=100000:
        assert bisect_right(div,100000) == 4930
        assert bisect_right(div,50000) == 3417


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--limit',type=int,default=100000)
    args = ap.parse_args()
    assert args.limit>=100
    examine(args.limit)
