#import "layout.typ": *
#set document(title: "Sums of numbers with prescribed irrationality exponents",
  author: "Daniel Campagnoli")
#show: layout
#set text(size: 11.95pt)
#set par(leading: .64em, spacing: .86em)
#let dimH = $op("dim")_"H"$
#let HH = $cal(H)$
#let RR = $bb(R)$
#let J = "https://doi.org/10.1007/s00025-023-02000-7"
#let S = "https://arxiv.org/pdf/2002.08228v5"
#let L = "https://arxiv.org/pdf/1208.1825v1"
#let M = "https://arxiv.org/pdf/2611.07177v1"
#let H = "https://arxiv.org/pdf/2309.13338v1"
#let U = "https://doi.org/10.1142/S179304211450002X"
#let P = "https://doi.org/10.1016/0019-3577(92)90010-I"
#paper-title([Sums of numbers with prescribed \ irrationality exponents], author: [Daniel Campagnoli  #h(6pt)#text(size: 9pt)[#link("https://github.com/campers/ai-maths")[AI-generated mathematics, manuscript and Lean proofs]]])

#tag[Abstract.]We determine which real numbers are sums of two irrationals of prescribed irrationality exponents. For #box[$2<=r<s<=r(r+1)$] the sum omits precisely the rationals. Above this threshold the omitted set has positive Hausdorff dimension, contrary to a conjecture of Schleischitz. We compute the dimension, obtaining $1\/6$ at $(2,7)$. The numbers admitting every pair of exponents are exactly the sums of an irrational of exponent two and a Liouville number. Their complement has measure zero and dimension one. Any three prescribed classes sum to the line. Lean verifies the main theorems.

= 1. Hausdorff dimension of the exceptional set

For an irrational real $x$, let $mu(x)$ be the supremum of the real $u$ such that $abs(x-a\/b)<b^(-u)$ for arbitrarily large positive integers $b$ and suitable integers $a$. Write $W_t$ for the irrationals with $mu(x)=t$. Thus $W_infinity$ is the set of Liouville numbers. For subsets of the line, $A+B={x+y : x in A, y in B}$.

Schleischitz #link(J)[\[6, Conjecture 2, p. 12\]] conjectured that $W_r+W_s$ omits a set of Hausdorff dimension zero for every $r,s in [2,infinity]$, chosen independently. See #link(J)[\[6, Definition 1, p. 7\]]. Put
$
  A_r = union.big_(t<=r) W_t, quad B_s = union.big_(s<=t<=infinity) W_t, quad
  E(r,s) = RR without (A_r+B_s).
$

#result([Theorem 1.])[Let $2<=r<=s<=infinity$, with $r$ finite. Then $W_r+W_s=A_r+B_s$. For $s=r$ this sum is $RR$. For $r<s<=r(r+1)$ it is $RR without bb(Q)$.

For $r(r+1)<s<infinity$, put $a=(s-r)\/r^2$. Then
$
  dimH E(r,s) = cases(
    display((s-r(r+1))/(r(s-2r))) &"if " s<=2r^2,
    display(((a sqrt(2r)-sqrt(a(r-2)+1))/(a r+1))^2) &"if " s>2r^2.
  ) quad (1)
$
Also $dimH E(r,infinity)=2\/r$. Whenever $d=dimH E(r,s)>0$, the Hausdorff measure $HH^(d)(E(r,s))$ is zero.]

In a representation $z=x+y$ with $x in W_s$, a good rational approximation to $x$ can force one to $y$. This happens if $z$ has a sufficiently good approximation at a compatible denominator. Sections 2–5 give a positive-dimensional set of such $z$, disproving the conjecture. Section 6 completes the dimension calculation for the auxiliary sets.

Theorem 4 in §7 characterises the missing sums. When the approximation condition fails, we construct both summands by choosing one prime at each stage. Sections 8–9 prove the upper bounds. The three-summand statement answers #link(J)[Problem 4 of \[6, p. 12\]].

#pagebreak()
= 2. Matching denominators

For each integer $N>=2$, Marques #link(M+"#page=29")[\[4, Proposition 10.1\]] constructed a real $z$ of finite exponent such that $z+x$ is irrational of exponent at least $N$ for every Liouville number $x$. We adapt his comparison to finite input exponents. A short disproof using known continued fraction results appears in §11.

#result([Lemma 2.])[Let $z in RR$, $w>2$, $theta>=1$ and $C>=1$. Suppose that for each $T>=1$ there are integers $p,q$ with
$
  T < q <= C T^theta, quad abs(z-p/q) <= 1/q^w . quad (2)
$
The fractions need not be reduced. Then $z in E(r,s)$ whenever $2<=r<w$ and
$
  r (1 + (theta r)/(w-r)) < s <= infinity . quad (3)
$
]

#tag[Proof.]By continuity choose $t$ with $r<t<w$ so that, on writing
$
  u = t/(w-t), quad v = t(1+ theta u),
$
we have $v<s$. For any $x in B_s$, there are arbitrarily large $b$ with $abs(x-a\/b)<b^(-v)$. This only uses orders strictly below the supremum. Take $T=b^u$ in (2). The lower and upper bounds on $q$ give, respectively,
$
  (q b)^t <= q^w, quad (q b)^t <= C^t b^v .
$
Indeed, $q^(w-t)>=b^t$ and $q b<=C b^(1+theta u)$. Hence
$
  abs(z-x-(p b-a q)/(q b)) <= 1/q^w + 1/b^v <= (1+C^t)/(q b)^t .
$
If $z-x$ is irrational, the errors are nonzero and every order below $t$ absorbs the constant as $q b$ tends to infinity. Hence $mu(z-x)>=t>r$. A rational difference also lies outside $A_r$. This gives $z in E(r,s)$, including when $s=infinity$. #qed

Write $U(w,theta)$ for the set of $z$ satisfying (2) with some $C>=1$ independent of $T$. Requiring (2) only for large $T$ gives the same set. One approximant beyond the cutoff works for the remaining range on increasing $C$. Every rational qualifies by using multiples of its denominator.

#result([Theorem 3.])[Let $w>2$ and $theta>=1$. If $theta<w-1$, then $U(w,theta)$ contains no irrationals. If #box[$theta>=w-1$], put
$
 beta=(2theta-w)/(theta-1), quad d=D(w,theta)=beta/w.
$
Then $dimH U(w,theta)=d$ and $HH^d U(w,theta)=infinity$. There is a compact set $F subset.eq U(w,theta)$ of irrationals of dimension $d$ with $HH^d F=infinity$, on which one constant $C$ suffices. For $theta=w-1$, every irrational in $U(w,theta)$ belongs to $W_w$.]

For example, $w=4$ and $theta=3$ give one compact set in $W_4$ missing from $A_2+B_s$ for every #box[$s>8$]. It has dimension $1\/4$ and infinite measure at that dimension.

#pagebreak()
= 3. Lower bounds for the exceptional set

#tag[Counterexamples at (2, 7) and (2, 30).]Take $r=2$, $w=7$ and $theta=6$. Theorem 3 gives a compact set $F subset.eq W_7$ of dimension $1\/7$. Since $34\/5<7$, Lemma 2 excludes $F$ from $W_2+W_s$ for every finite $s>=7$. Both $(2,7)$ and $(2,30)$ therefore disprove Conjecture 2.

#tag[Proof of the lower bounds.]For $a=(s-r)\/r^2>1$, condition (3) reads $theta<a(w-r)$. With $theta=w-1$, this holds as soon as
$
 w > w_0 = (a r-1)/(a-1) = (r(s-2r))/(s-r(r+1)) > r.
$
Lemma 2 and Theorem 3 give $dimH E(r,s)>=1\/w$ for every such $w$. Letting $w$ decrease to $w_0$ proves the first bound in (1).

Suppose now that $s>2r^2$, so $a>2-1\/r$. Write
$
 m=sqrt(2r), quad n=sqrt(a(r-2)+1), quad P=a m+n, quad b=2a-1,
$
and take
$
 w=(m P)/b, quad theta_* = 1+(n P)/b .
$
Here $w-r=(r+m n)\/b>0$. Direct expansion gives
$
 theta_*=a(w-r), quad theta_* -(w-1) = n ((a-1)m-n)/b >0 ,
$
since $((a-1)m)^2-n^2=b(a r-2r+1)>0$. For $w-1<=theta<theta_*$, Lemma 2 and Theorem 3 give #box[$dimH E(r,s)>=D(w,theta)$]. Let $theta$ increase to $theta_*$. The identities $2theta_*-w=m n$ and #box[$(a m-n)P=b(a r+1)$] give
$
 D(w,theta_*) = (b/P)^2 = ((a m-n)/(a r+1))^2 .
$
We took the limit of lower bounds for the same set $E(r,s)$. Every application of Lemma 2 has strict inequality in (3).

Finally, for $s=infinity$ take any $w>r$. Let $theta$ tend to infinity to obtain $dimH E(r,infinity)>=2\/w$, then let $w$ decrease to $r$. #qed

== Minimum denominator growth in (2)

Suppose that an irrational $z$ satisfies (2). To prove the first assertion of Theorem 3, take $a\/b$ with #box[$b>=1$] and $0<delta=abs(z-a\/b)<=b^(-w)$. Use $T=delta^(-1\/w)>=b$ in (2). The resulting rational has error strictly less than $delta$, so
$
  1/(b q) <= abs(a/b-p/q) <= 2delta, quad T^(w-theta) <= 2C b.
$
For $theta<w-1$ this bounds $b$, contrary to (2). At $theta=w-1$ it gives $delta>=(2C b)^(-w)$, a bound that holds also for larger errors. Together with the arbitrarily large denominators in (2), this gives $mu(z)=w$.

#pagebreak()
= 4. A tree of reduced fractions

Fix $theta>=w-1$. Then $1<=beta<2$ and $beta(theta-1)=2theta-w$. Choose $A>=1$ large enough that
$
  (4096A)^beta <= A^2 .
$

== Children of a reduced fraction

Start at $p\/q=0\/1$. At each reduced fraction $p\/q$ choose integers $a,b$ with $abs(a q-p b)=1$ and $0<=b<=q$. Bézout’s identity and reduction of $b$ modulo $q$ give such a choice. Use $(a,b)=(1,0)$ at the root. Put
$
  m=ceil(256 A q^(theta-1)), quad n=ceil(A q^(theta-w+1)) .
$
Take all the children
$
  (P,Q)=k(p,q)+j(a,b), quad m<k<=8m, quad 1<=j<=n, quad gcd(k,j)=1 .
$
The columns $(p,q)$ and $(a,b)$ form a matrix of determinant $plus.minus 1$. Its inverse has integer entries. Thus each child is reduced and distinct pairs give distinct fractions.

The number $N$ of children is at least $m n$. In the full rectangle $1<=k<=8m$, $1<=j<=n$, at most
$
  8m n sum_(h=2)^n 1/h^2 <= 6m n
$
pairs have a common divisor greater than one. To see the bound $3\/4$ on the sum, keep the first term and bound the terms from $h=3$ on by $1\/(h-1)-1\/h$. Discarding the strip $k<=m$ costs at most another $m n$ pairs.

Set $R=4096 A q^theta$. Both exponents in the definitions of $m,n$ are nonnegative. Hence $m<=257A q^(theta-1)$ and $n<=2A q^(theta-w+1)$. Using $0<=b<=q$ gives
$
 R/16 <= Q <= R, quad
 N >= 256 A^2 q^(2theta-w) >= 256 (R/q)^beta . quad (4)
$

The exponent $beta$ makes the powers of $q$ in (4) agree. In particular, $N\/R^beta$ exceeds $1\/q^beta$ by a fixed factor. We will use this factor to obtain infinite measure.

== Nesting and separation

Attach to $p\/q$ the closed interval of radius $1\/(64q^w)$ about it. Each child interval lies inside, since $Q>=2q$ and
$
 abs(P/Q-p/q)= j/(q Q) <= 1/(128q^w) .
$
Two child centres are at least $1\/(Q_i Q_j)$ apart. By (4), $Q_j<=16Q_i$, so each radius is at most $1\/(4Q_i Q_j)$. Thus the gap between the two intervals is at least $1\/(2R^2)$. In increasing order, intervals whose indices differ by $ell$ are at least $ell\/(2R^2)$ apart.

#pagebreak()
= 5. Critical Hausdorff measure

Let $F$ be the intersection over all levels of the unions of the intervals at that level. It is compact. Every point of $F$ lies on a unique infinite path. A rational $a\/b$ cannot lie on such a path. Once $q>b$, the reduced centre $p\/q$ differs from $a\/b$ by at least $1\/(b q)$, greater than the radius. For each $T>=1$ the first denominator on the path exceeding $T$ is at most $4096 A T^theta$ by (4). This proves (2) uniformly on $F$.

== Local lower bound for Hausdorff measure

Write $F_(p\/q)$ for the part of $F$ below a vertex $p\/q$. Starting there, assign to $u in [0,1)$ the child with index $floor(N u)$, numbered from zero in increasing order of centre. Continue with $N u-floor(N u)$ as the next parameter. The nested intervals shrink to a point $Z(u) in F_(p\/q)$.

For two parameters, let $Delta$ denote their current distance. While they choose the same child, $Delta$ becomes $N Delta$, so $Delta\/q^beta$ cannot decrease by (4). Distinct parameters must eventually split, since all distances are at most one and the denominators tend to infinity.

At the first split, let $ell>=1$ be the difference of the indices in absolute value. Then #box[$Delta<=(ell+1)\/N<=2ell\/N$]. Writing $z,z'$ for the two image points and $q$ for the denominator at the split, we have
$
 (Delta/q^beta)^(w\/beta)
 <= Delta/q^w <= (2ell)/(N q^w)
 <= (2 dot 4096^2 ell)/R^2 <= 4 dot 4096^2 abs(z-z') .
$
The first inequality uses $Delta<=1$ and $w>beta$. The third uses $N q^w>=A^2 q^(2theta)$. By monotonicity the same bound on the left holds with the initial parameters and the initial denominator.

Consequently $Z$ is injective. With $K=4 dot 4096^2$ the map $Z(u) mapsto u\/(K q^beta)$ has Hölder exponent $d=beta\/w$ and constant at most one, since $K^d<=K$. Its image has length $1\/(K q^beta)$. Applying it to covers of the coded subset gives
$
  HH^d (F_(p\/q)) >= 1/(K q^beta) .
$

== Additivity over disjoint subtrees

If $HH^(d)(F_(p\/q))>=c\/q^beta$ at every vertex for a common $c>0$, additivity over the disjoint compact children gives the stronger bound
$
  HH^(d)(F_(p\/q)) >= sum_i c/Q_i^beta >= (N c)/R^beta >= (256c)/q^beta .
$
Starting with $c=1\/K$ and iterating proves $HH^(d)(F)=infinity$.

#pagebreak()
= 6. Hausdorff dimension bound for $U(w,theta)$

We prove $dimH U(w,theta)<=d$. It is enough to fix an integer $C>=1$, since increasing the constant preserves (2). Write $S$ for the set satisfying (2) with this $C$. Choose $e>d$ and
$
  beta<h<min(2,w e), quad B>1, quad B^(w e-h)>=4 .
$
For $X>=1$ and $a in RR$, put
$
  S(X,a)=S inter [a-X^(-w),a+X^(-w)] .
$

== Counting rational centres

At each $z in S(X,a)$ use (2) with $T=B X$. Group the denominators as
$
  Y<=q<B Y, quad Y=B^(j+1) X, quad j=0,1,2,dots .
$
A nonempty group has $Y<=C(B X)^theta$. Its centres $v=p\/q$ satisfy $abs(v-a)<=2X^(-w)$. Distinct centres are separated by at least $(B Y)^(-2)$ even if some representations are unreduced. The group therefore contributes at most
$
   1 + 4 B^2 Y^2 X^(-w) quad "sets" quad S(Y,v).
$
Their union over all groups covers $S(X,a)$.

For all sufficiently large $X$ this count is at most $2(Y\/X)^h$ in every group. Indeed,
$
 (4 B^2 Y^2 X^(-w))/(Y\/X)^h
 <= 4 B^2 (C B^theta)^(2-h) X^(theta(2-h)-w+h),
$
and the exponent is $(theta-1)(beta-h)<0$. The constant term is at most $(Y\/X)^h$.

== Summation of covering costs

Assign to $S(X,a)$ the cost $(2X^(-w))^e$. For a fixed $j$ the sum of the new costs divided by the old one is at most
$
  2(Y\/X)^(h-w e) <= 2 dot 4^(-j-1) <= 2^(-j-1) .
$
Summing over $j>=0$ bounds the total cost of the children by the parent’s cost. Iterating $k$ times gives a cover of total cost at most $(2X^(-w))^e$ with all diameters at most $2(B^k X)^(-w)$. Hence $HH^(e)(S(X,a))<infinity$ for all sufficiently large $X$.

Fix one such $X$. The sets $S(X,a)$ with rational $a$ cover $S$. Their dimensions are at most $e$, so $dimH S<=e$. Letting $e$ decrease to $d$ proves the upper bound. Together with §5 this proves Theorem 3. #qed

#pagebreak()
= 7. A criterion for missing sums

#result([Theorem 4.])[Let $2<=r<=s<=infinity$, with $r$ finite. For any real $z$ the following are equivalent.

+ $z in E(r,s)$.
+ $z in.not W_r+W_s$.
+ There exist real $t>r$ and $K>0$ with $t(1+K)<s$ such that for every sufficiently large real $P$ some integers $u,v$ satisfy
$
  1<=v<=P^K, quad abs(z-u/v)<=(P v)^(-t). quad (5)
$
]

#tag[Proof.]The first statement implies the second by inclusion. Reduction of $u\/v$ in (5) preserves both inequalities. To deduce the first statement from (5), take $x in B_s$ and use (5) at each large $P=b$ with $abs(x-a\/b)<b^(-t(1+K))$. There are arbitrarily large such $b$. Since $b v<=b^(1+K)$, the difference $z-x$ has approximants of denominator $b v$ with error at most $2(b v)^(-t)$. Since $b v>=b$ tends to infinity, either $z-x$ is rational or $mu(z-x)>=t>r$. In either case $z-x in.not A_r$.

This implication also gives Lemma 2. With $t,u$ as in its proof use (2) at $T=P^u$ and take #box[$K>theta u$] so close that $t(1+K)<s$. Then $q<=P^K$ eventually, and $q^(-w)<=(P q)^(-t)$.

== Construction of the summands

Suppose the third statement fails. For each admissible pair $t,K$ there are arbitrarily large $P$ at which no fraction satisfies (5). We may vary the pair at each step. We construct $x in W_s$ and #box[$y=z-x in W_r$] by nesting closed intervals for $x$. A parent interval of length $0<lambda<1$ determines a reflected interval of the same length for $y$.

At step $n>=1$ we approximate one coordinate, alternately $x$ and $y$, by a fraction with prime denominator. Call the selected coordinate the _source_. For each coordinate of prescribed finite exponent $w$ put
$
 nu_w=w, quad R_(w)(n)=w+1/n, quad F_(w)(n)=w+1/(2n+2).
$
At infinite order set $nu_(infinity)(n)=r+n+1$, $R_(infinity)(n)=nu_(infinity)(n)+2$ and $F_(infinity)(n)=nu_(infinity)(n)+1$. Both choices give $nu_w<F_w$ and $2<F_w<min(R_(w)(n),R_(w)(n+1))$.

Write $nu$ for the source value of $nu_w$. Each coordinate $xi in {x,y}$ has a cutoff $L_xi>1$. With #box[$R=R_(w)(n)$] we require
$
 100/(1-2^(2-R)) (L_xi^(-R)/lambda+L_xi^(2-R)) < 1/100 . quad (6)
$
Choose the cutoffs to satisfy (6) at $n=1$ on $[0,1\/2]$. We will find a child of length $P^(-nu)$ at a large scale $P$. Put $k_xi=nu\/F_(w)(n)$ for coordinate $xi$ of order $w$. For both coordinates, every point of the child must satisfy
$
 abs(xi-a/b)>b^(-R) quad (a in bb(Z), b in bb(N), L_xi<=b<=P^(k_xi)). quad (7)
$
The next cutoffs will be $P^(k_xi)$. Since $F_w>nu_w$, the source always has $k_xi<1$.

#pagebreak()
== Counting excluded numerators

Fix the parent, its cutoffs and the exponents for this step. We shall choose a scale $P$, then a prime $P<p<=c_n P$, and finally an integer $m$ such that $m\/p$ belongs to the middle half of the source interval. We set the source equal to $m\/p$ at the centre of the child. This gives at least $lambda p\/2-1$ candidates, all contained in the parent once $P^(-nu)<lambda\/2$.

Fix either coordinate. In the count, suppress the indices $xi,w,n$. Failure of (7) somewhere on such a child implies
$
  abs(Z-(m/p+a/b))<= b^(-R)+P^(-nu), quad L<=b<=P^k . quad (8)
$
For the other coordinate $Z=z$. For the source take $Z=0$ and negate $a$. If $p$ divides $b$, a change in $m$ can be offset by changing $a$. We reserve the choice of prime to prevent this. First count the exclusions with $p$ not dividing $b$, uniformly in $p>P$.

#tag[Small denominators.]Choose $0<eta<k$ with $eta R<=1$. Group $b<P^eta$ by $B<=b<2B$, #box[$B=2^j L$], $j>=0$. The error in (8) is at most $2 B^(-R)$ since $B^R<=P$ and $nu>=2$. The values #box[$Z-a\/b$] relevant to this group lie in an interval of length at most $lambda+4 B^(-R)$. Distinct values differ by at least $1\/(4B^2)$. There are at most
$
  1+4 B^2(lambda+4 B^(-R))<=17+4 lambda B^2
$
of them. Each excludes at most $1+4p B^(-R)<=5p B^(-R)$ numerators $m$. Summing over the groups, the number of exclusions is at most
$
  100p sum_(j>=0) ((2^j L)^(-R)+lambda (2^j L)^(2-R))
  <= (100p (L^(-R)+lambda L^(2-R)))/(1-2^(2-R)) < (lambda p)/100
$
by (6).

#tag[Large denominators.]For $P^eta<=b<=P^k$ the error is at most $2 b^(-F)$ since $k F=nu$ and $R>F$. Cover $[eta,k]$ by a fixed number $J$ of intervals $[sigma,sigma+Delta]$ with $sigma>=eta$ and $2Delta<eta(F-2)$. In one interval $P^sigma<=b<=P^(sigma+Delta)$.

Fix this interval and restrict to denominators prime to $p$. By (8) the sums lie within $2P^(-sigma F)$ of $Z$. Distinct sums have distance at least $1\/(p b b')$. For equal sums, the prime divides $(m-m')b b'$, hence divides $m-m'$. Thus $m=m'$ because the source interval has length less than one. The number of excluded numerators in this interval is at most
$
  1+4p P^(2Delta-sigma(F-2)).
$
Dividing by $lambda p$ gives a bound tending to zero uniformly in $p>P$. The number of intervals is fixed, so the large denominators coprime to $p$ exclude fewer than $lambda p\/100$ candidates for all large $P$.

#tag[Multiples of the prime.]A multiple of $p$ in (8) requires $P<b<=P^k$, so $k>1$. This is possible only for $y$ when the source is $x$. Indeed the source has $k<1$ and when $y$ is the source the other power is $r\/F_s<1$. If $r=s$ both powers are always less than one.

#pagebreak()
== Choosing the scale and the prime

Fix $eta,Delta,J$ for each coordinate. We choose $c_n$ and any needed $t,K$ before choosing $P$. If both powers are at most one, take $c_n=4$, any large $P$ and any prime between $P$ and $4P$. In particular no pair $t,K$ is needed when $r=s$.

Otherwise use the $J$ intervals for $y$, put $c_n=2^(J ceil(k)+2)$ and choose
$
   r<t<F, quad K=k-1>0, quad t(1+K)=t k<nu<=s.
$
Here $t,K$ may depend on $n$, even when $s=infinity$ and $K$ grows without bound. Choose $P$ arbitrarily large among the scales at which (5) has no solution for this pair. All other requirements on the scale hold for sufficiently large $P$.

For each interval $[sigma,sigma+Delta]$ list the reduced fractions of denominator at most $min(P^k,P^(sigma+Delta))$ that lie within $2 P^(-sigma F)$ of $z$. These lists are independent of $p$. By separation, each list has at most
$
  1+4P^(2Delta-sigma(F-2)) < 2
$
entries for large $P$. Exclude the primes greater than $P$ dividing any listed denominator $v$. Each $v<=P^k$ has fewer than $k$ such prime factors. Applying Bertrand’s postulate to $2^j ceil(P)$ for #box[$0<=j<=J ceil(k)$] supplies an unexcluded prime with $P<p<=c_n P$.

If (8) held with $p$ dividing $b$, then the sum in (8) would have reduced denominator $v$ dividing $b$ and would occur on a list. Since $p$ does not divide $v$, we have $p v$ dividing $b<=P^k$. Hence #box[$v<P^K$] and $b>P v$. Once $P^(F-t)>=2$ we obtain
$
 abs(z-(m/p+a/b))<=2 b^(-F)<=(P v)^(-t),
$
contrary to the choice of scale. The other exclusions for the two coordinates together cost at most $4 lambda p\/100$, so some candidate survives.

== Inductive choice of scales

For each coordinate require $P^(k_xi)>2L_xi$ and, after the first step, $P^(k_xi)$ larger than the preceding prime. For $R'=R_(w)(n+1)$ the two terms inside the parentheses of (6) at the next step are
$
 P^(nu-k_xi R') quad "and" quad P^(k_(xi)(2-R')) .
$
Both tend to zero since $R'>F_w>2$. Thus (6) holds on the child. In particular, for the present source the next range in (7) includes $p$, since $k_xi<1$. Excluding the centre $m\/p$ then costs a radius $p^(-R')=o(P^(-nu))$. The same estimate (6) controls all forbidden intervals when we switch coordinates.

Take also $P>=2^n$ and $c_n<=P^(1\/n)$. At the unique limit point, (7) covers every sufficiently large denominator for both coordinates. Any rational coordinate would violate (7) at multiples of its denominator. Since $R_(w)(n)$ decreases to $w$ for finite $w$, the irrationality exponent is then at most $w$. Each coordinate $xi$ is the source infinitely often. Since $p<=P^(1+1\/n)$ we get
$
 abs(xi-m/p)<=P^(-nu)/2<=p^(-nu n\/(n+1)).
$
This gives every smaller order and arbitrarily large orders for $x$ if $s=infinity$. #qed

#pagebreak()
= 8. An upper bound from smaller denominators

When $s=r$, Theorem 4 leaves no possible obstruction. For $r<s$ all rationals satisfy (5) using their fixed denominator. Assume now that $r<s<infinity$. Put
$
 a=(s-r)/r^2, quad d=1/a .
$
For each $z in E(r,s)$ and every sufficiently large $X$, some reduced $u\/b$ satisfies
$
 1<=b<X, quad abs(z-u/b)<=X^(-d) b^(-r). quad (9)
$
Indeed use $P=X^(d\/t)$ in (5). We have $K\/t<(s-t)\/t^2<a$, and reducing the fraction only weakens the error bound. For irrational $z$ these denominators tend to infinity, since the distance from $z$ to all fractions of bounded denominator is positive.

Suppose a reduced $p\/q$ with $X<=q<2X$ satisfies $abs(z-p\/q)<=1\/(4q^2)$. This occurs at arbitrarily large scales for irrational $z in E(r,s)$. Choose $p\/q$ by (9) at a scale $Y$ with $Y^(-d)<=1\/4$, then take $X=q$. For any $X<=q<2X$, applying (9) at $X$ gives a distinct fraction since $b<X<=q$. Its distance from $p\/q$ is at least $1\/(q b)$, so
$
 1/(2q b) <= abs(z-u/b) <= X^(-d)b^(-r), quad abs(p/q-u/b)<=2 X^(-d)b^(-r). quad (10)
$
Consequently $b^(r-1)<=4 X^(1-d)$. For $a<=1$ this rules out all irrational $z$. For $a>1$, substituting this lower bound on $X$ in (9) gives
$
 abs(z-u/b)<=4^(1\/(a-1)) b^(-w_0), quad w_0=(a r-1)/(a-1).
$
Thus every irrational $z in E(r,s)$ has $mu(z)>=w_0$.

== Counting by denominators

Take $a>1$, $V>w_0$ and put
$
 delta=d/(V-r), quad h(V)=2-(V-2)/(a(V-r)-1) .
$
Then $0<delta<1$ and $1<h(V)<2$. For positive integers $M,X_0$ let $Z=Z_(M,X_0)$ consist of the irrational $z in E(r,s)$ with $abs(z)<=M$ for which (9) admits $b>=X^delta$ for every $X>=X_0$. These sets cover all irrational $z in E(r,s)$ with $mu(z)<V$. Indeed, for such $z$ the denominators in (9) eventually satisfy
$
 b^(-V)<=abs(z-u/b)<=X^(-d)b^(-r), quad b>=X^(d\/(V-r)).
$

For $X=2^j$, $j>=0$, let $N_j$ count the reduced $p\/q$ with $X<=q<2X$ and #box[$abs(z-p\/q)<=1\/(4q^2)$] for some $z in Z$. We claim that for each $h(V)<alpha<2$,
$
 N_j <= C X^alpha quad (j>=0) . quad (11)
$

#pagebreak()
For large $X$ each counted fraction has a parent $u\/b$ from (9) for the same $z$. Since $X^(-d)<=1\/4$ and $r>=2$, this parent is counted in $N_i$ for $B=2^i<=b<2B$, with $i<j$ and $2B>X^delta$. By (10) its children lie within $2X^(-d) B^(-r)$ and have gaps at least $1\/(4X^2)$. Their number is at most #box[$1+16 X^(2-d) B^(-r)$]. If there is a child, its distance from the parent is also at least $1\/(4X^2)$, so the count is at most $24 X^(2-d) B^(-r)$.

Assuming (11) for $i<j$ gives
$
 N_j <= 24 C X^(2-d) sum_(i<j, 2B>X^delta) B^(alpha-r)
 <= 24 dot 2^(r-alpha) C j X^(2-d+delta(alpha-r)) .
$
Here $2-d+delta(alpha-r)<alpha$ is equivalent to $h(V)<alpha$. Thus (11) follows for all sufficiently large $j$, independently of $C$. Each initial count is finite, so choosing $C$ to cover the initial segment proves (11) by induction.

For $v>2$, each $z in Z$ with $mu(z)>v$ admits reduced fractions of arbitrarily large denominator $q$ with error below $q^(-v)<=1\/(4q^2)$. For each large $J$ the intervals of radius $2^(-j v)$ around the centres in (11) with $j>=J$ therefore cover this part of $Z$. For $e>alpha\/v$ the total cost is at most
$
  C 2^e sum_(j>=J) 2^(j(alpha-v e)) arrow.r 0 quad (J arrow.r infinity).
$
Letting $alpha$ decrease to $h(V)$ gives dimension at most $h(V)\/v$. By taking countably many rational brackets $v<mu(z)<V$ we get
$
 dimH E(r,s) <= sup_(V>=w_0) h(V)/V . quad (12)
$
Indeed, for any number above this supremum, the brackets with $h(V)\/v$ below that number cover all finite orders in question by continuity. Rationals are countable. Liouville numbers have dimension zero by the same sum with $O(2^(2j))$ fractions on each bounded interval and $v$ arbitrarily large.

= 9. Sharpness and critical measure

Let $D$ be the right side of (1). Return to $m=sqrt(2r)$, $n=sqrt(a(r-2)+1)$, $P=a m+n$ and #box[$b=2a-1$] from §3. Direct expansion gives
$
 D V (a V-a r-1)-(b V-2a r)
 = cases(
   a D (V-w_0)(V-2r) &"if " s<=2r^2,
   a D (V-m P\/b)^2 &"if " s>2r^2.
 )
$
The left side is $V(a V-a r-1)(D-h(V)\/V)$. For $V>=w_0$ the first two factors are positive. In the first case $w_0>=2r$, so both cases give $h(V)\/V<=D$. Equality holds at $w_0$ in the first case, and at $m P\/b>w_0$ by §3 in the second. This proves (1).

For $s=infinity$, (5) forces $mu(z)>=t>r$ for irrational $z in E(r,infinity)$. The elementary count just used gives the upper bound $2\/r$. In both positive ranges the critical measure vanishes. The sets $E(r,s)$ increase with $s$. By the strict inequality #box[$t(1+K)<s$] in Theorem 4, $E(r,s)$ is the union of $E(r,s')$ over rational $s'$ with $r(r+1)<s'<s$. Each has strictly smaller dimension. Increasing $a$ lowers $w_0$ and strictly raises $h(V)$ at the old maximiser. Every finite value is below #box[$2\/r$]. Countable subadditivity gives the claimed nullity. This proves Theorem 1. #qed

#pagebreak()
= 10. Exceptional sets for two and three summands

Schleischitz #link(S+"#page=10")[\[6, Remark 1\]] notes that each pair sum is null or conull. His #link(J)[Corollary 5 (p. 12)] credits Chalebgwa and Morris with a covering by four classes of sufficiently large order. On the same page he asks whether three always suffice.

One range of triples follows from #link(S+"#page=7")[\[6, (13)\]] and #link(S+"#page=10")[\[6, (21)\]]. If #box[$(5+sqrt(17))\/2<r<=s<infinity$] and #box[$2<=u<r(r-1)\/(2r-1)$], the dimension $2\/u$ of $z-W_u$ exceeds the bound #box[$2(2r-1)\/(r^2-r)$] for the complement of $W_r+W_s$. Thus the translate meets the sum.

#result([Corollary 5.])[For all $u,r,s in [2,infinity]$ we have
$
  inter.big_(a,b in [2,infinity]) (W_a + W_b) = W_2 + W_infinity,
  quad W_u + W_r + W_s = RR .
$
The complement of the intersection has Lebesgue measure zero and Hausdorff dimension one.]

#tag[Proof.]First, $W_infinity+W_infinity=RR$ by #link("https://www.renyi.hu/~p_erdos/1962-18.pdf#page=2")[Erdős \[1, p. 60\]]. Indeed $W_infinity$ is a dense $G_delta$ set by intersecting the open dense unions of punctured rational neighbourhoods at each integer order and denominator cutoff. It meets $z-W_infinity$ for every $z$ by Baire’s theorem.

Order a pair as $r<=s$. For finite $r$, Theorem 1 gives
$
 W_2 + W_infinity subset.eq A_r + B_s = W_r + W_s .
$
This proves the identity since the pair on the left occurs in the intersection. Its complement has dimension one and zero length by Theorem 1. Full measure also follows by fixing a Liouville summand and translating $W_2$.

Now order a triple as $u<=r<=s$. If $r$ is finite, every irrational satisfying (5) has exponent at least $t>r$ since the reduced denominators tend to infinity. Hence $W_u subset.eq W_r+W_s$ by Theorem 4. Theorem 1 gives $W_u+W_u=RR$, so substituting in one summand suffices. If $r=s=infinity$, those two alone cover the line and $W_u$ is nonempty by Theorem 1 or density. #qed

== The case $r=2$

For $2<s<=6$ only rationals are missing. The dimension is $(s-6)\/(2(s-4))$ for $6<s<=8$ and $(1-4\/s)^2$ for $s>8$, with limit one.
#block(width: 100%, height: 160pt, above: 10pt, below: 6pt)[
  #let x(s) = 27pt + (s - 2) * 12.2pt
  #let y(h) = 119pt - 104pt*h
  #let f(s) = if s <= 6 {0} else if s <= 8 {(s - 6)/(2*(s - 4))} else {calc.pow(1 - 4/s, 2)}
  #for h in (0, .25, .5, .75, 1) {
    place(top+left, line(start: (x(2), y(h)), end: (x(36),y(h)), stroke: .5pt + rule))
    place(top+left, dx: 0pt, dy: y(h)-3pt, text(9.4pt, fill: muted)[#h])
  }
  #for s in (2,6,8,12,18,24,30,36) {
    place(top+left, dx: x(s)-4.7pt, dy: y(0)+6pt, text(9.5pt, fill: muted)[#s])
  }
  #for s in (8,30) {
    place(top+left, line(start: (x(s),y(0)), end: (x(s),y(f(s))), stroke: .55pt + muted))
  }
  #for j in range(340) {
    let s = 2+j/10
    place(top+left, line(start: (x(s),y(f(s))), end: (x(s+.1),y(f(s+.1))), stroke: (paint: blue, thickness: 1.75pt, cap: "round")))
  }
  #for s in (6,7,8,30) {
    place(top+left, dx: x(s)-2.45pt, dy: y(f(s))-2.45pt, circle(radius: 2.45pt, fill: ink))
  }
  #place(top+left, dx: x(7)-20pt, dy: y(f(7))-8pt, text(10.3pt)[1/6])
  #place(top+left, dx: x(8)-15pt, dy: y(f(8))-16pt, text(10.3pt)[1/4])
  #place(top+left, dx: x(30)-17pt, dy: y(f(30))-17pt, text(10.3pt)[169/225])
  #place(top+left, dx: 201pt, dy: 140pt, text(10pt)[Exponent $s$])
]
#note[Figure 1. Hausdorff dimension of $RR without (W_2+W_s)$. The two positive branches meet at $s=8$.]

#pagebreak()
#set text(size: 11.65pt)
#set par(leading: .60em, spacing: .80em)
= 11. Earlier results and proof verification

A strong Liouville number has convergent denominators satisfying $log q_(n+1)\/log q_n -> infinity$. By #link(P)[Petruska \[5, Theorem 1\]], its sum with any Liouville number is rational or Liouville. Thus strong Liouville numbers lie outside $W_r+W_infinity$ for finite $r$, as noted in #link(S+"#page=11")[\[6\]]. They form a set of dimension zero. The construction of #link(M+"#page=29")[Marques \[4, Proposition 10.1\]] uses a number of finite exponent. Condition (5) imposes one approximation order and bounds the denominator power. His Definition 1.1 requires all positive integer orders, with a denominator power for each.

== A counterexample from the Sun–Wu dimension formula

For $w>2$, #link(U)[Sun and Wu \[7\]] give dimension $1\/w$ for the set on which $log a_(n+1)\/log q_n -> w-2$, where $a_n$ and $q_n$ are the partial quotients and convergent denominators. There $q_(n+1)=q_n^(w-1+o(1))$. The same growth on a set of dimension $1\/w$ follows from #link(L+"#page=2")[Fan, Liao, Wang and Wu \[2, Theorem 1.1 and (2.4)\]] with $psi(n)=floor((w-1)^n)+n$. Here $psi$ is strictly increasing. Their (2.4) gives $log q_n=psi(n)(1+o(1))$ since $n=o(psi(n))$.

For $r(r+1)<s<infinity$, suppose (3) holds with $theta=w-1$. Choose $epsilon>0$ so small that $w-epsilon>r$ and (3) persists for #box[$(w-epsilon,w-1+epsilon)$]. For all sufficiently large $T$, the first $q_n>T$ satisfies
$
 q_n<=T^(w-1+epsilon), quad abs(z-p_n/q_n)<=1/(q_n q_(n+1))<=q_n^(-w+epsilon) .
$
Lemma 2 and the limit $w$ decreasing to $w_0$ give $dimH E(r,s)>=1\/w_0$. This refutes the conjecture and is sharp up to $s=2r^2$.

== Prescribed scales

The formula $D(w,theta)$ also occurs for a different set in #link(H+"#page=5")[Hussain and Ward \[3, Theorem 1.9\]]. In one dimension take their $beta(Q)=Q^2$, $tau=w\/2$ and $log Q_(j+1)\/log Q_j -> theta$. Their centres at level $Q$ form a maximal $Q^(-2)$-separated set. Fractions with denominator at most $Q$ leave the open interval $(0,1\/Q)$ empty, so maximality fails for large $Q$. In (2) the denominator may depend on both $z$ and $T$.

== Formal verification

Lean 4 verifies the main results (Theorems 1, 3 and 4, Lemma 2 and Corollary 5) and the equivalence of the exponent definitions. #link(J)[Equation (6) of \[6, p. 6\]] uses distinct rational approximants in lowest terms and allows equality in the error bound. The formal proof uses none of the dimension results cited here. The comparisons and the alternative proof in this section are informal.
#block[
#set text(size: 10.3pt)
#set par(leading: .48em, spacing: .53em, justify: false)
#tag[References]

#set par(hanging-indent: 1.42em)
\[1\] P. Erdős. #link("https://www.renyi.hu/~p_erdos/1962-18.pdf")[_Representations of real numbers as sums and products of Liouville numbers._] Michigan Math. J. 9 (1962), 59–60.

\[2\] A.-H. Fan, L.-M. Liao, B.-W. Wang and J. Wu. #link(L)[_On the fast Khintchine spectrum in continued fractions._] #link("https://doi.org/10.1007/s00605-013-0530-1")[Monatsh. Math. 171 (2013), 329–340.]

\[3\] M. Hussain and B. Ward. #link(H)[_Liminf approximation sets for abstract rationals._] #link("https://doi.org/10.1007/s00209-025-03841-4")[Math. Z. 311 (2025), article 42.]

\[4\] D. Marques. #link(M)[_Mahler’s problem on Liouville numbers II. Rational maps._] arXiv:2611.07177v1 (2026).

\[5\] G. Petruska. #link(P)[_On strong Liouville numbers (a problem of P. Erdős)._] Indag. Math. (N.S.) 3 (1992), 211–218.

\[6\] J. Schleischitz. #link(J)[_Metric results on sumsets and Cartesian products of classes of Diophantine sets._] Results Math. 78 (2023), article 215. #link(J)[Conjecture 2, p. 12.] #link(S+"#page=11")[arXiv:2002.08228v5, p. 11.]

\[7\] Y. Sun and J. Wu. #link(U)[_A dimensional result in continued fractions._] Int. J. Number Theory 10 (2014), 849–857.
]
#note[Daniel Campagnoli directed the project. AI agents developed the mathematics and wrote the paper and Lean proofs.]
