"""Loss and cost certificates at four dyadic square switches."""
from pathlib import Path
import sys
from math import prod
from flint import arb,ctx,fmpz

sys.path.insert(0,str(Path(__file__).resolve().parent))
from superchampions import candidates, second_bracket, slopes, exponent
from landau import primes, cost, maxima


def charge(q,h,i):
    return q-i if h==1 else q**(h-1-i)*(q-1)**(1+i)


def bracket(R,h,i,D):
    def f(q):
        return charge(q,h,i)-R*arb(q).log()
    if f(3)>D:
        return None
    def above(bar):
        if f(3)>bar:
            return 3
        assert f(3)<bar
        low, high = 3,6
        while f(high)<bar:
            low,high=high,2*high
        assert f(high)>bar
        while high>low+1:
            middle=(low+high)//2
            if f(middle)>bar:
                high=middle
            else:
                assert f(middle)<bar
                low=middle
        assert f(low)<bar and f(high)>bar
        return high
    return above(-D),above(D)


def check(j,p,i):
    ctx.prec = j+180
    R=arb(2)**j/arb(2).log()
    c=charge(p,2,i)
    D=abs(c-R*arb(p).log())
    # The competitor would have smaller loss and can change the exponent
    # of 2 only by moving to the other tied choice.
    assert D>0 and D<2**(j-1)
    # At j+1 the other tie in the permutation problem is j. In the
    # matrix problem it is j+2. Include that exact cost difference!
    sign = 1 if i==1 else -1
    first=bracket(R,1,i,D)
    a,b=first
    assert arb(3)-i-R*arb(3).log() < -D
    assert a-1>2*R
    lo,hi=bracket(R,1,i,0)
    assert lo==hi
    left,right=lo-1-i,hi-i
    # At the switched prime only, equality |f|=D occurs.
    # Include a slightly larger search window, proving no further prime
    # is ambiguous even there.
    band = D+arb(1)/16
    h=2
    found=[]
    while True:
        pair=bracket(R,h,i,band)
        if pair is None:
            break
        l,r=pair
        assert r-l<10000
        for q in range(l,r):
            if q%2 and fmpz(q).is_prime():
                found.append((int(q),h))
        h+=1
    print('price',j,'row',i,'loss',D.str(9),'near',found,'stop',h)
    assert found==[(p,2)]
    # Any improvement must correct the square. Its sign equals the
    # sign of the optional change at 2. Only first powers can offset it.
    for jump in (0,2**j):
        amount=c+jump
        # For an altered first power the distance to the real cutoff
        # is less than twice its objective penalty. Their sum is <2D.
        assert 3*D<amount and amount+3*D<left, (amount,D,left)
        print('clearance',jump!=0,
              (min(arb(amount),arb(left-amount))-3*D).str(8))


def persistent_gap():
    # On [t_j, t'_j) both x/log x and (x-1)/log x are in (R-1,R+1).
    # An odd discrepancy can occur only at a higher switch at R.
    j,p = 28,65537
    assert list(candidates(j)) == [(p,2)]
    assert list(candidates(j,257,0,second_bracket)) == [(p,2)]
    ctx.prec = 180
    R = arb(2)**j / arb(2).log()
    L = arb(p).log()
    assert fmpz(p).is_prime() and R > p
    assert charge(p,2,1) < (R-1)*L < (R+1)*L < charge(p,2,0)
    # The V exponent is 2, the U exponent 1. The exponents at 2 agree.
    assert charge(p,1,0) < (R-1)*L and (R+1)*L < charge(p,3,1)
    gap = p-1
    assert arb("0.000169225385") < gap/(R+1) < gap/R < arb("0.000169225386")
    print("index 28 throughout window, V-U",gap,"scaled between",gap/(R+1),gap/R)


def direct():
    j,p=6,17
    ctx.prec=200
    z=slopes(j,0)[0]
    assert arb(1000)*arb(2).log()>2**j*arb(1000).log()+1
    orders=[]
    for s in (1,2):
        fs = [(2,2**(j+1))]
        for q in primes(1000)[1:]:
            a = exponent(q,s,z)
            if a:
                fs.append((q,q**a))
        m=prod(v for _,v in fs)
        costs=[sum(cost(q,v,i) for q,v in fs) for i in (0,1)]
        orders.append((m,costs))
    assert orders[0][0]*p==orders[1][0]
    for i in (0,1):
        best=maxima(max(C[i] for _,C in orders),i)
        for m,C in orders:
            assert best[C[i]]==m
    print('direct index 6', [c for _,c in orders])


if __name__=='__main__':
    for j in (6,28,37,210):
        one=list(candidates(j))
        assert one==list(candidates(j,257,0,second_bracket))
        assert len(one)==1
        (p,h),=one
        assert h==2 and fmpz(p).is_prime()
        for i in (0,1):
            check(j,p,i)
    direct()
    persistent_gap()
