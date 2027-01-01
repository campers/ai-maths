#import "layout.typ": *
#set document(title: "Maximal orders of integral matrices and permutations", author: "Daniel Campagnoli", date: none)
#show: layout
#set text(size: 12.6pt)
#set par(leading: .76em, spacing: .96em)
#let ZZ = $bb(Z)$
#let RR = $bb(R)$
#let braces(v) = $lr(\{#v\})$
#let GL = math.op("GL")
#let li = math.op("li")
#let N = "https://www.impan.pl/shop/en/publication/transaction/download/product/82933"
#let bhp = "https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31"
#let arias = "https://arxiv.org/pdf/2407.02094v1#page=1"
#let sha = "https://www.ms.uky.edu/~xsh228/MA761_FA18/riemann-zeta.pdf#page=34"
#let mert = "https://math.colgate.edu/~integers/graham17/graham17.pdf#page=1"
#let ans = "https://arxiv.org/pdf/1306.1657#page=14"

#paper-title([Maximal orders of integral \ matrices and permutations], author: [Daniel Campagnoli  #h(6pt)#text(size: 9pt)[#link("https://github.com/campers/ai-maths")[AI-generated mathematics, manuscript and Lean proofs]]])

#tag[Abstract.]Let $G(n)$ be the greatest finite order of an element of $GL_(n)(ZZ)$ and $g(n)$ the greatest order of a permutation of $n$ letters. We prove Nicolas’s conjecture $G(n)\/g(n)=(log n)^(1+o(1))$ and the two prime-sum estimates he conjectured in the same paper. A sieve counts small primes for which the optimal exponent is close to an integer. For a finer comparison we approximate both logarithms by their fractional optima with error $O(exp(-c sqrt(log n)))$. Under sampling with weights $1\/n$, the logarithm of $G(n)\/(g(n) log n)$ has a nondegenerate limiting distribution with mean $2 gamma-log 2$. Under uniform sampling it has no limiting distribution.

= 1. Growth exponent of $G(n)\/g(n)$

A permutation matrix gives $g(n)<=G(n)$. Landau’s theorem for permutations and #link("https://doi.org/10.1006/jabr.1998.7481")[Levitt and Nicolas’s theorem] for matrices give the same leading term $sqrt(n log n)$ for their logarithms. Their difference grows much more slowly.

#result[Theorem 1.][As $n$ tends to infinity,
$
 log frac(G(n),g(n))=log log n+
 O(frac(log log n, log log log n)). #h(1em) (1)
$]

All logarithms are natural. In #link(N+"#page=3")[Theorem 2 of his 2000 paper], Nicolas gave the lower exponent one, an unconditional upper bound $exp(O((log log n)^2))$ for the quotient and an upper exponent three under the Riemann hypothesis. He conjectured exponent one. Theorems 1 and 2 have complete Lean proofs (§§18–20).

The exponent leaves open the possibility of an equivalent $C log n$. We exclude every such constant in §12. The proof of the exponent itself ends in §5 if one uses Nicolas’s comparison inequalities. A second deduction in §8 compares the two fractional optima directly. Sections 15–17 sharpen the error in (1).

#pagebreak()

= 2. Prime powers at a cutoff

For $s=1,2$ and large $x$ define
$
 rho=frac(x-(s-1), log x), quad Z=log rho, quad R=log Z,
$
$
 b_(s)(t)=frac(Z+log log t-s log(1-1/t), log t), quad
 a_p=floor(b_(s)(p)).
$
Letters $p,q$ denote primes unless specified otherwise. In the notation of #link(N+"#page=20")[Nicolas, Lemma 10, (5.20)–(5.23)],
$
 S_(s)(x)=sum_(p<=x) p^(a_p-1), quad S_1=U, quad S_2=V.
$
The exponents arise from the cost of adding one prime factor to an order. Above the first power, the cost of passing from $p^(j-1)$ to $p^j$ is $p^j (1-1/p)^s$, with one small exception at 2. The logarithmic gain is $log p$. Thus for $p<=x$ and large $x$, $a_p$ is the last exponent whose incremental cost is at most $rho log p$. Section 6 gives the details.

#result[Theorem 2.][For both $s=1$ and $s=2$,
$
 frac(S_(s)(x),rho)= R+O(R\/log R). #h(1em) (2)
$
In particular $U(x) tilde.op V(x) tilde.op (x\/log x) log log x$.]

These are the equivalents conjectured after Lemma 10. As in that lemma, small exponents supply the principal term. For the remaining primes, replacing the final power by its continuous upper bound gives too much. We retain the fractional part $braces(b_(s)(p))=b_(s)(p)-a_p$ in the identity
$
 frac(p^(a_p-1),rho)=frac(log p,p (1-1/p)^s) p^(-braces(b_(s)(p))). #h(1em) (3)
$
On $P<p<=2P$ this last factor is appreciable on arcs of width $1\/log P$. The number of integers in such an arc can be comparable to the total number of primes in the block. We will need an estimate on multiples, so that a sieve can supply the additional factor $1\/log P$.

#pagebreak()

= 3. The contribution of small exponents

Fix a sufficiently large constant $A$ and let $K=floor(Z\/(A R^2))$. For $2<=j<=K+1$ define $y_j$ by
$
                y_j^j=rho log y_j (1-1/y_j)^(-s). #h(1em) (4)
$
For $t>=2$ the function $b_(s)(t)$ is decreasing when $Z$ is large. This follows by differentiation with respect to $log t$. We have $b_(s)(y_j)=j$. Bracket $log y_j$ between $Z\/j$ and $2Z\/j$ and substitute in (4) to obtain, uniformly,
$
 log y_j=frac(Z+O(R),j), quad
 (A R^2)\/2<=log y_(K+1)<=2A R^2.
$
Also $y_2<x$ and $b_(s)(x)>=1$. The primes with $a_p=1$ contribute $(1+o(1))rho$ to $S_s$, by the prime number theorem.

For $2<=j<=K$, exponent $j$ occurs on $y_(j+1)<p<=y_j$. We use the classical prime number theorem with remainder
$
 pi(t)=li(t)+O(t exp(-c sqrt(log t))).
$
Here $pi(t)$ counts primes and $li(t)=integral_2^t d u\/log u$. This form follows for example from #link(sha)[Shao, Theorem 5.6] at modulus one. By partial summation
$
 sum_(p<=y)p^(j-1)=integral_2^y frac(t^(j-1),log t) d t
                      +O(y^j exp(-c' sqrt(log y))).
$
The constant is uniform in $j>=2$. Bound the part up to $sqrt(y)$ trivially. On the rest, integration of $(j-1)t^(j-2)t$ absorbs the derivative factor.

At $y=y_j$ substitute $v=t^j$ in the integral. The result is $li(y_j^j)-li(2^j)$, equal to $(rho\/j)(1+O(1\/Z))$ by (4) and $li(v)=v\/log v+O(v\/log^2 v)$. The total remainder from the prime number theorem is
$
 O(rho Z^2 exp(-c' sqrt(A\/2) R))=o(rho)
$
for sufficiently large $A$. Removing the lower end through $y_(j+1)$ costs at most $y_(j+1)^j << rho Z exp(-A R^2\/2)$ per level. In all, with $H_k=sum_(l<=k)1\/l$,
$
   frac(1,rho) sum_(p<=x, a_p<=K) p^(a_p-1) = H_K+o(1)= R+O(log R). #h(.4em) (5)
$

#pagebreak()

= 4. Exponential sums on multiples

Write $e(u)=exp(2 pi i u)$ and put $d=floor((log R)\/(2log 2))$. We work with $R$ sufficiently large that $d>=3$.

#result[Lemma 3.][Fix $C>0$. Let $P$ satisfy $5R\/d<=L=log P<=C R^2$. For integers $1<=m<=P^(1\/5)$ and $1<=h<=L$, uniformly for each fixed $B>0$,
$
 abs(sum_(P<m u<=2P) e(frac(h Z,log (m u)))) <<_(B,C) frac(P,m) R^(-B). #h(1em) (6)
$]

Set $M=P\/m$, $f(t)=h Z\/log(m t)$. On $[M,2M]$ we have
$
 (-1)^d f^((d))(t) = h Z t^(-d)
 integral_0^infinity u(u+1) dots (u+d-1)(m t)^(-u) d u.
$
Indeed $1\/log v=integral_0^infinity v^(-u)d u$ for $v>1$. The unsigned derivative is decreasing. The product from $u$ to $u+d-1$ lies between $(d-1)!u$ and $(d-1)!u exp(u H_(d-1))$. Since $L<=log (m t)<=L+log 2$ and $H_(d-1)=o(L)$,
$
 M^d abs(f^((d))(t))=exp(R+O_(C)(d log d+log R)). #h(1em) (7)
$
Here $d log d+log R=o(R\/d)$. For $lambda$ and $Lambda$ the minimum and maximum of the absolute derivative, $M>=exp(4R\/d)$ gives
$
 frac(Lambda,lambda M)<=e^(-3R\/d), quad
 frac(Lambda^2,lambda)<=e^(-2R), quad
 frac(1,lambda M^d)<=e^(-R\/2).
$
Apply #link(arias)[Arias de Reyna, (2)] to $(-1)^d f$ on this interval. We have $floor(M)>d$. With $D=2^d$, his bound for the left side of (6) divided by $M$ is at most 11 times the largest of the three quantities on the left above raised respectively to the powers $2\/D$, $1\/(D-2)$ and $2\/D$. As $D<=sqrt(R)$, this proves (6).

Section 14 proves (6) directly by differencing, independently of the cited estimate. The sieve requires a bound proportional to the number of terms $P\/m$. A saving independent of $m$ on a bound of order $P$ would be lost on summing the errors.

#pagebreak()

= 5. Distribution of small primes in short arcs

#result[Lemma 4.][For $P$ in the range of Lemma 3 and an arc $I$ of length at most $1\/L$ in $RR\/ZZ$, we have
$
 \# lr(\{P<p<=2P : braces(b_(s)(p)) in I\}) <<_C P\/L^2. #h(1em) (8)
$]

By differentiation, $b_(s)(t)-Z\/log t=(log L)\/L+O((log L)\/L^2)$ throughout the block. After translating the arc, it suffices to count primes for which $Z\/log p$ lies within $2\/L$ of some given $v$ modulo one. Set $J=floor(L\/4)$. A nonnegative trigonometric majorant is
$
 B(z)=frac(pi^2,4J^2) abs(sum_(j=0)^(J-1) e(j(z-v)))^2.
$
Indeed $J abs(z-v)<=1\/2$ on the nearest lift, so the sine quotient has modulus at least $2J\/pi$. The constant coefficient is $pi^2\/(4J)$ and the sum of absolute coefficients is $pi^2\/4$.

== Selberg weights

Let $T=floor(P^(1\/10))$. With $mu$ the Möbius function and $phi$ the totient, set
$
 D=sum_(r<=T) frac(mu^2(r),phi(r)), quad
 w_i=frac(mu(i)i,phi(i)D)
     sum_(j<=T\/i, gcd(j,i)=1) frac(mu^2(j),phi(j)) quad (i<=T).
$
We have $D>=H_T$. Group $1\/n$ by the product of the distinct prime factors of $n$. For each squarefree product $r$, the infinite group sums to $1\/phi(r)$. Also $w_1=1$ and $abs(w_i)<=1$, by including in $D$ every product of such a $j$ with a divisor of squarefree $i$.

Writing $w_i\/i$ as the sum of $mu(r\/i)mu(r)\/(phi(r)D)$ over multiples $r<=T$ of $i$ gives by inversion
$
 sum_(r divides i, i<=T) w_i\/i=frac(mu(r),phi(r)D) quad (1<=r<=T).
$
Thus, with $[i,j]$ the least common multiple,
$
 sum_(i,j<=T) frac(w_i w_j,[i,j])=sum_(r<=T) phi(r) (sum_(r divides i,i<=T) w_i\/i)^2=1\/D. #h(.6em) (9)
$
With absolute values the left side is $O(L^3)$. Replace each $abs(w_i)$ by one and use $sum_(r<=T) phi(r) H_(floor(T\/r))^2 \/ r^2 << L^3$.

#pagebreak()

== Selberg sieve bound for the arc count

Each counted prime contributes at least one to
$
 sum_(P<n<=2P) B(Z\/log n)
                       (sum_(i divides n, i<=T) w_i)^2.
$
Expand the square. For the constant Fourier coefficient count multiples of $[i,j]$. By (9) the contribution is $O(P\/(L D)+T^2\/L)$. For the remaining coefficients apply (6) with $m=[i,j]<=T^2<=P^(1\/5)$. The frequency has absolute value at most $J$, and negative frequencies are handled by conjugation. By the absolute bound following (9), their total contribution is
$
                O_(C)(P L^3 R^(-12)).
$
Since $L<=C R^2$ and $D>=H_T$, these estimates give (8).

== Completion of Theorem 2

Recall from §3 that $log y_(K+1)<=2 A R^2$. We need only primes up to this cutoff. Those with $log p<=5 R\/d$ contribute $O(R\/d)$ to the normalized sum in (3), by $sum_(p<=y) (log p)\/p << log y$.

For the rest use successive dyadic blocks starting at $P=exp(5 R\/d)$, with $C=2A+1$ in Lemma 4 to include the last full block. Split the fractional parts into arcs indexed by $j=floor(L braces(b_(s)(p)))$. In each arc the summand in (3) is at most $O((L\/P) exp(-j))$. Therefore the full block contributes
$
                    O((P\/L^2)(L\/P) sum_(j>=0) exp(-j))=O(1\/L).
$
The sum over the blocks costs $O(log R)$ because $L$ increases by $log 2$ at each step. Together with (5) this proves (2), as $d$ has order $log R$.

== The exponent from Nicolas’s inequalities

By #link(N+"#page=26")[Nicolas (6.11)], $log(G(n)\/g(n))$ is at most
$
 frac(V(x'),2 sqrt(n\/log n)) (1+frac(log log n,2log n))+ O(1).
$
Equation (6.13) gives the reverse inequality with $U(x)$ in place of $V(x')$. Both cutoffs equal $sqrt(n log n)(1+O((log log n)\/log n))$ by his §6 or the calculation in §6 below. Substitution of (2) proves (1).

#pagebreak()

= 6. Fractional maxima

Write $g_0=g$ and $g_1=G$. For $a>=1$ set
$
 c_(i)(p,a)=p^a (1-1/p)^i, quad c_1(2,1)=0, quad c_(i)(p,0)=0,
$
where the exception overrides the general rule. The order criteria in #link(N+"#page=2")[Nicolas (1.3)–(1.4)] give, for $n>=2$,
$
 g_(i)(n)=max lr(\{product_p p^(a_p) : sum_p c_(i)(p,a_p)<=n, a_p in bb(N)_0\}).
$
The first increment costs $p-i$, apart from the free factor two for matrices. For $j>=2$ the cost increment is
$
 Delta_(i)(p,j)=p^(j)(1-1/p)^(i+1), quad Delta_1(2,2)=2.
$
The costs do not decrease with $j$. Order the increments by increasing $Delta_(i)(p,j)\/log p$, putting earlier exponents first in ties. Stop before the first one that would exceed the budget. Write $rho_(i)(n)$ for the ratio of this omitted increment. Tied increments give the same price in either order.

For every $rho>0$ an upper bound is
$
 F_(i,p)(rho)=max_(a in bb(N)_0) (a log p-c_(i)(p,a)\/rho),
$
$
 log g_(i)(n)<=U_(i)(n,rho)=n\/rho+sum_p F_(i,p)(rho). #h(1em) (10)
$
The sum is finite. At $rho=rho_(i)(n)$ the chosen exponents, including zeros, all maximize their local terms. Taking just enough of the next increment to fill the budget gives $U_i$ exactly if fractions are allowed.

Let $X$ be the large solution of $(X-i)\/log X=rho_(i)(n)$. Then $rho_(i)(n)$ tends to infinity and the prefix includes each prime below $X$, none above it. An endpoint tie costs $O(X)$. The unused budget is at most $rho_(i)(n) log X=O(X)$. Each selected higher power is at most $4X$, so the total extra cost is $O(X^(3\/2))$. The prime number theorem as in §3 gives
$
 n=li(X^2)+O(X^2 exp(-c sqrt(log X))),
$
$
 X=sqrt(n log n) (1+O((log log n)\/log n)). #h(1em) (11)
$
The same calculation applies to Nicolas’s cutoffs, with a possible change at one tied increment.

#pagebreak()

= 7. Rounding by high powers

#result[Theorem 5.][For some $c>0$, either $i$, each fixed $0<delta<59\/80$ and every integer $abs(t)<=n^delta$,
$
 log g_(i)(n+t)=U_(i)(n+t,rho_(i)(n))+O_(delta)(exp(-c sqrt(log n))). #h(.4em) (12)
$]

We prove the finer part first. Put $rho=rho_(i)(n)$, $Z=log rho$ and $J=floor(sqrt(Z))$. Measure costs in units of $rho$. Given a signed target change $T$ with $abs(T)<=C Z$, we will alter integer exponents at the local maxima in (10). The change $w$ in normalized cost and change $v$ in log value will satisfy
$
                 v<=w<=T, quad T-v=O_(C)(exp(-J\/6)). #h(1em) (13)
$
Any fixed number of primes can be excluded. The first inequality follows from optimality at $rho$.

== Differences of neighboring cutoffs

Set $m=floor(J\/16)$. For $J<=j<=J+m$ let $b_j$ be the large solution of $j b_j-log b_j=Z$. Thus $b_j=(Z+O(log Z))\/j$, and $b_j-b_(j+1)$ is bounded below by a positive constant. For $0<=r<=m$ put
$
 A_r=sum_(l=0)^r (-1)^l binom(r,l)b_(J+l)
     =(1+o(1))frac(Z r!,J(J+1) dots (J+r)). #h(1em) (14)
$
For uniformity in $r$, solve $z B(z)=Z-log z+log(z B(z))$ in $abs(z B-Z)<=4 log Z$ by contraction for $Re z>0$, $1\/2<abs(z)<4J$. Iteration starting at $z B=Z$ gives a holomorphic function, using principal logarithms. It agrees with $b_j$ at the indicated integers.

For real $u in [J,J+m]$ and $1<=r<=m$, Cauchy’s bound on the circle of radius $u r\/(r+1)$ yields
$
 abs((frac(d,d u))^r (B(u)-Z\/u)) << (r+1) log Z frac(r!,u^(r+1)).
$
Indeed $abs(z)>=u\/(r+1)$ on that circle. The bound is $o(1)$ times the absolute derivative of order $r$ of $Z\/u$, even for $r=m$. Integrate over $u=J+u_1+dots+u_r$, $0<=u_l<=1$, to obtain the corresponding signed difference. For $Z\/u$ the answer is $Z integral_0^1 x^(J-1)(1-x)^r d x$, giving (14). The case $r=0$ follows directly.

#pagebreak()

== Signed changes of exponent

It follows that $A_0 asymp J$, $0<A_(r-1)\/A_r=O(J)$ and
$
 A_m << J 16^(-m)=O(exp(-J\/6)),
$
since $(log 16)\/16>1\/6$. Reserve $epsilon=exp(-J\/5)$. If $0<=T<epsilon$, make no changes. Otherwise let $l$ be the least nonnegative integer for which $T+l A_0>=epsilon$. Start with $-l A_0$. Approximate $T+l A_0-epsilon$ from below by taking as many whole copies as possible of $A_0,A_1,dots,A_m$ in succession. This leaves less than $A_m$. Each coefficient is $O_(C)(J)$. Expanding (14) uses $O_(C)(J 2^m)$ signed terms $b_j$, counting multiplicities. Cancel opposite terms at the same $j$.

Put $t_j=exp(b_j)$. For each positive term choose an unused prime above $t_j$ and increase its exponent from $j-1$ to $j$. For each negative term choose one below and decrease its exponent from $j$ to $j-1$. Take distances between 1 and $t_j exp(-J\/3)$. The windows for distinct levels are disjoint. As $log t_j>=(16\/17+o(1))J$, each window contains an interval of length $t_j^(0.6)$. The bound of #link(bhp)[Baker, Harman and Pintz, p. 562] gives $>> t_j^(0.525)\/log t_j$ primes in a subinterval. This exceeds the required number.

The actual threshold solves
$
              p^(j)(1-1/p)^(1+i)\/log p=rho.
$
It lies between $t_j$ and $t_j+1$. The log shortfall at $t_j$ is at most $3\/t_j$, and the logarithmic derivative is at least $(j-1)\/p$ nearby. Adjacent increments differ by a factor $p$. Thus every specified change is available.

Since $t_j^j\/rho=b_j$, the unsigned normalized costs and log values each equal $b_j+O(J^2 exp(-J\/3))$. The total error is
$
                 O_(C)(J^3 2^m exp(-J\/3))=o(epsilon).
$
The reserve ensures $w<=T$ and proves (13), also for a negative target.

Taking $T$ equal to the unused budget divided by $rho$ proves (12) for $t=0$. This already suffices for the distribution theorem. Nicolas’s Lemmas 6 and 7 give bounded error. For permutations, #link("https://www.numdam.org/article/JTNB_2008__20_3_625_0.pdf#page=19")[Deléglise, Nicolas and Zimmermann (2008), p. 642, after (43)] already state that an $o(1)$ bound can be obtained. Their bound $B$ controls $rho$ times the log error by (36) and (42). They cite work of Nicolas and Zakic then in preparation. Formula (12) gives a rate for both groups.

#pagebreak()

== Perturbing the dimension

For $abs(t)<=n^(0.732)\/2$, #link(N+"#page=23")[Nicolas, Proposition 3] gives expansions for both log increments with an additive $O(1)$ term. To prove (12) in full, first use additions just above $X$ or removals just below $X$, as appropriate, excluding the endpoint. The same #link(bhp)[short-interval bound] gives $>> X^(0.525)\/log X$ primes on each side within distance $2 X^(0.525)$. On the left start the subinterval at $X-2X^(0.525)$. All these primes have exponent zero or one as required.

The initial budget discrepancy is $t+O(X)$. We can reduce its magnitude to $O(X)$ using $O(1+n^delta\/X)=O(1+X^(2delta-1))$ such primes. Each costs $X+O(X^(0.525))$ before normalization and loses at most $O(X^(-0.475) log X)$ in log value relative to normalized cost. Since $2delta-1<0.475$, the total loss is $O_(delta)(X^(-kappa))$ for some $kappa>0$. The remaining signed discrepancy divided by $rho$ is $O(Z)$. The high powers in (13) are disjoint from these first powers. Applying (13) proves Theorem 5.

= 8. Comparison of the fractional maxima at a common price

Fix a common large $rho$. Let $X_i$ denote the large solution of $(X_i-i)\/log X_i=rho$. In (10) take the largest maximizing exponent at every prime. For $p<=X_i$ it equals $floor(b_(1+i)(p))$, using the common $rho$. Above $X_i$ it is zero.

For a positive selected exponent $a$ the cost difference is $p^(a-1)$. This also holds at 2 since both selected exponents there are at least two. Substituting the first maximizing exponent in the second problem, then the second in the first, gives
$
 frac(U(X_0),rho)<=U_1(n,rho)-U_0(n,rho)<=frac(V(X_1),rho). #h(.6em) (15)
$
The inequalities hold prime by prime, so they apply to a restricted sum as well.

At $rho=rho_0(n)$ the middle expression bounds $log(G(n)\/g(n))$ from above up to the error in (12). At $rho=rho_1(n)$ it bounds it from below to the same precision. At either slope $log rho tilde.op (log n)\/2$ by (11). This proves Theorem 1 from Theorem 2 without the comparison inequalities of Nicolas.

The next step separates the finitely many low primes at each scale before applying (15) to the rest. For those low primes we retain the exact difference of the two maximizing values.

#pagebreak()

= 9. Periodic terms and the limiting law

Write
$
 A(n)=log frac(G(n),g(n) log n), quad
 L_p=log p, quad h_p=1\/(p-1), quad r_p=log(1+h_p).
$
#result[Theorem 6.][Give the integers $2<=n<=N$ probabilities proportional to $1\/n$. The variables $A(n)$ converge in law, with convergence of every fixed absolute moment. The limiting mean and variance are
$
 m=2 gamma-log 2, quad
 sigma^2=sum_p (L_p (r_p-h_p+h_p^2)-r_p^2)>0. #h(.5em) (16)
$
For the uniform probabilities on the same integers, there is no limiting law for $A(n)$.]

Here $gamma$ is Euler’s constant. The geometric mean of $G(n)\/(g(n) log n)$ under the first weights tends to $exp(2 gamma)\/2=1.586109479 dots$.

== Periodic contribution of a single prime

Allow all integer exponents and put
$
 f_(p)(z)=max_(a in ZZ) (a L_p-exp(a L_p-z)), quad
 D_(p)(z)=f_(p)(z+r_p)-f_(p)(z).
$
Since $f_(p)(z+L_p)=f_(p)(z)+L_p$, the continuous function $psi_p=D_p-r_p$ is $L_p$-periodic with mean zero. The maximizing exponent jumps where consecutive values agree. Let $u$ represent $z-log((p-1)\/L_p)$ in $[0,L_p)$. Off the jumps, $f'_(p)(z)=p L_p exp(-u)\/(p-1)$. Integrating over an interval of length $r_p$ gives
$
 D_(p)(z)=cases(
  L_p h_p exp(-u) & quad 0<=u<log(p-1),
  L_(p)(1-(1-h_p)exp(L_p-u)) & quad log(p-1)<=u<L_p.
 ) #h(.4em) (17)
$
Thus $D_2=log 2$ and $D_3$ is nonconstant. Both the supremum and total variation on a period of $psi_p$ are $O(L_p\/p)$, and its Lipschitz constant is $O(L_p)$. The period average of $D_p^2$ is
$
 L_p (frac(h_p^2(1-h_p^2),2)+r_p-2(1-h_p)h_p
       +frac((1-h_p)^2(2h_p+h_p^2),2)),
$
which simplifies to $L_(p)(r_p-h_p+h_p^2)$. Its difference from $r_p^2$ is $O(L_p\/p^2)$.

#pagebreak()

= 10. Uniform reduction to a finite sum

Take $t=log n$ with $Y<=t<=2Y$. Define the smooth function $z$ by
$
 li(x_*^2)=exp(t), quad z(t)=log(x_*\/log x_*).
$
Thus $z(t)=t\/2+O(log t)$ and $z'(t)=1\/2+O(1\/t)$ by differentiation. For a sufficiently large fixed $C$, put $B=exp(C log^2 Y)$. We claim, uniformly on the indicated interval,
$
 A(n)=2 gamma-log 2+sum_(p<=B) psi_(p)(z(t))+o(1). #h(1em) (18)
$

At either slope of §8, the estimate for $n$ immediately above (11) gives $Z=log rho=z(t)+O(exp(-c' sqrt(Y)))$ since the derivative of $li(X^2)$ is $X\/log X$. Replacing $X$ by $X-1$ in the numerator of the matrix slope costs less.

Consider the difference of fractional optima in (15). For every prime $p<=B$ both maximizing exponents tend to infinity uniformly, since $log B=o(Y)$. Hence the difference of the two local maxima is exactly $D_(p)(Z)$, even at 2. The Lipschitz bound following (17) shows that replacing $Z$ by $z(t)$ in their sum costs
$
 O(B log B exp(-c' sqrt(Y)))=o(1).
$

For $p>B$ apply the bounds (15) to the restricted sum. Both normalized prime sums there are
$
                        log(Z\/log B)+gamma+o(1). #h(1em) (19)
$
Indeed, the level at exponent one contributes $1+o(1)$. Use §3 with a new cutoff $K=floor(b_(s)(B))=Z\/log B+O(1)$ at $X_i$. The levels $2<=j<K$ are complete and give $sum_(j=2)^(K-1)1\/j+o(1)$. The possibly cut last level contributes $O(1\/K)$ by the same estimate for the full level. Since $log y_K>=log B$, the normalized prime number theorem error is $O(Z^2 Y^(-c' sqrt(C)))=o(1)$ for $c' sqrt(C)>2$.

Finally, by #link(mert)[Mertens’ product theorem],
$
             sum_(p<=B) r_p = log log B+gamma+o(1).
$
This term cancels $-log log B$ in (19) and supplies a second $gamma$. As $log Z=log t-log 2+o(1)$, the two bounds from §8 agree up to $o(1)$ and prove (18). The error in (12) is small enough to retain the constant.

#pagebreak()

= 11. The contribution of a growing set of primes

Use normalized $L^2$ norms on any interval of $z$ of length comparable to $Y$. For $2<=P<=B$, $L=log(2P)$, and any subset of the primes $P<p<=2 P$ we have
$
 norm(sum_p psi_p)_2 << frac(L^2,sqrt(P))+frac(L^(5\/2),sqrt(Y)). #h(1em) (20)
$
To see this, expand each function in $e(k z\/L_p)$. Its coefficient at zero vanishes. The bound on variation gives
$
                 abs(hat(psi)_(p)(k))<<L\/(P abs(k)) quad(k!=0).
$
Truncating at $abs(k)<=P$ costs $O(L\/sqrt(P))$ in total norm by Parseval for each prime, then the triangle inequality. The norm on the interval is at most twice the period norm since $L=o(Y)$.

Fix $1<=k<=P$. Frequencies $k\/L_p$ and $k\/L_q$ differ by at least $c k abs(p-q)\/(P L^2)$ by the mean value theorem. Integrating each cross term gives
$
 norm(sum_p a_p e(k z\/L_p))_2^2
             << (1+frac(P L^3,k Y)) sum_p abs(a_p)^2.
$
Indeed, the normalized integral of a nonconstant exponential is bounded by $O(1\/Y)$ divided by its absolute frequency. Apply $2 abs(a_p a_q)<=abs(a_p)^2+abs(a_q)^2$ and sum $1\/abs(p-q)$ even over the integers. With $a_p=hat(psi)_(p)(k)$ the norm is at most a constant times
$
           frac(L,k sqrt(P))+frac(L^(5\/2),k^(3\/2)sqrt(Y)).
$
Summing over $k$ and its negatives proves (20). This order of summation avoids any need for uniform separation between different harmonics.

Each dyadic sum is bounded in supremum by $O(1)$ from §9 and the prime counting bound. For fixed $q>=2$ its normalized $L^q$ norm is therefore bounded by a constant times the right side of (20) raised to $2\/q$. The part with $P$ in the denominator has summable dyadic tails. The part with $Y$ in the denominator sums to at most a fixed power of $log Y$ times $Y^(-1\/q)$, tending to zero. For $1<=q<2$ use the $L^2$ bound directly.

#pagebreak()

= 12. Probability model for the prime contributions

The estimates in §11 hold also with $z=z(t)$ and normalized $d t$ on $[Y,2Y]$, since $z'$ is bounded above and below by positive constants there. They transfer to the corresponding normalized discrete weights $1\/n$ at $t=log n$. Indeed,
$
           log(1+1\/n)=1\/n+O(1\/n^2).
$
The finite sums and each fixed absolute power $q>=1$ of them have supremum and Lipschitz constant at most $exp(O_(q)(log^2 Y))$ by §9. Multiplying by the mesh $O(exp(-Y))$ makes the error negligible, including at the endpoints. For (18), keep its uniform $o(1)$ outside the powers and apply the triangle inequality in norm.

Let $cal(H)$ be the closure of the flow
$
 z arrow.r.bar (z mod L_p)_p quad "in" product_p RR\/(L_p ZZ).
$
Write $omega_p$ for the coordinates on this compact group with normalized Haar measure. The limiting law in Theorem 6 is that of
$
                   2 gamma-log 2+sum_p psi_(p)(omega_p). #h(1em) (21)
$
For any fixed finite truncation, averaging a continuous test along the flow over a long interval gives its Haar average. It suffices by uniform approximation to check characters, each of which is either constant one on the closure or a nonconstant exponential along the flow. This conclusion survives the time change since $d t\/d z=2+O(1\/Y)$, then the discrete sampling by the mesh estimate.

Each pair of distinct coordinates is uniform on its two-dimensional torus, by irrationality of $L_p\/L_q$. The centered terms are therefore orthogonal. This proves convergence in $L^2$ and (16), with positive variance from $p=3$. No independence of larger families is assumed. Passing (20) for fixed finite sets to Haar averages gives convergence in every finite $L^q$, $q>=1$, by the same dyadic estimate.

For bounded Lipschitz tests and each fixed $L^q$ norm we may now take a fixed truncation, let $Y$ grow, then let the truncation tend to infinity by §11. Smaller positive moments follow by uniform integrability. Finally split $[1,log N]$ by successive halvings of the upper endpoint. These interval limits give the full logarithmic limit, since any bounded initial segment has vanishing weight.

The nonconstant limit excludes an equivalent $G(n)\/g(n) tilde.op C log n$ with $C>0$. Tightness excludes convergence of $G(n)\/(g(n) log n)$ to zero or infinity.

#pagebreak()

= 13. Uniform and logarithmic sampling

Let $xi=1\/log 3$. Using (18) with the tail estimate of §11 gives
$
 lim_(N->infinity) frac(1,log N) sum_(2<=n<=N)
     frac(A(n)e(-xi z(log n)),n)
        =hat(psi)_3 (1)!=0. #h(1em) (22)
$
Finitely many initial terms may be omitted. In the finite truncations no other prime has an integer harmonic at $xi$, by unique factorization. On a period starting at the jump, $f'_3$ is a positive multiple of $exp(-u)$. Its first Fourier coefficient is nonzero. Integrating on a moving interval of length $0<r_3<L_3$ multiplies it by a nonzero factor, proving (22).

Replace $A(n)$ by its truncation to $[-H,H]$. For $H$ fixed and sufficiently large the averages in (22) remain bounded away from zero in modulus, since the change is bounded by the logarithmic second moment divided by $H$.

Suppose now that the laws for uniform sampling up to $N$ had a weak limit. The ordinary averages of this bounded continuous truncation would tend to some $b$. Subtract $b$, so the partial sums are $o(N)$. The weight $e(-xi z(log u))\/u$ has modulus $1\/u$ and derivative $O(u^(-2))$. Partial summation gives zero in the limit after division by $log N$. The constant $b$ gives zero as well by the averaging argument of §12. This contradiction proves the last assertion of Theorem 6.

== Numerical estimate of the variance

The coefficients of $p^(-a)$ in $r_p-h_p+h_p^2$ and $r_p^2$ are $(a-1)^2\/a$ and $2H_(a-1)\/a$ for $a>=2$. Möbius inversion gives
$
 sum_p p^(-a)=sum_(j>=1) frac(mu(j),j) log zeta(a j), quad
 sum_p frac(log p,p^a)=-sum_(j>=1) mu(j)frac(zeta'(a j),zeta(a j)).
$
For $k=a j> M>=10$, both $log zeta(k)$ and $-zeta'(k)\/zeta(k)$ are bounded by $4 dot 2^(-k)$ from the series and the integral test. At most $k$ pairs have this product. The total tail is at most $sum_(k>M)8 k^2 2^(-k)<=100 M^2 2^(-M)$. Real ball arithmetic at 256 bits with $M=160$ gives
$
               0.04141112123149 < sigma^2 < 0.04141112123150 .
$

#pagebreak()

= 14. A direct proof of Lemma 3

We give the differencing argument to make uniformity in the derivative order explicit. Keep $M$, $f$ and $d$ from §4. Set
$
             H=floor(M exp(-R\/d)), quad eta=exp(-R\/(4d^2)).
$
Then $M>=exp(4R\/d)$ and $1\/H<eta$. Write $Delta_b f(t)=f(t+b)-f(t)$. For $0<=j<=d-1$ let $D_j$ be the largest absolute sum of
$
               e(Delta_(b_j) dots Delta_(b_1)f(t)),
$
divided by $M$, over integer intervals and integer shifts $eta H<=b_l<=H$ keeping every argument in $[M,2M]$. The phase at $j=0$ is $f$. We have
$
                D_j^2 << 1\/H+eta+D_(j+1) quad(j<d-1) #h(1em) (23)
$
with an absolute constant. In fact, extend the summand by zero and sum $H$ consecutive translates. Cauchy–Schwarz over at most $M+H+2$ positions gives a diagonal contribution $O(1\/H)$ after normalization. At a positive shift below $H$ the correlation on the overlap is a sum with one extra difference. Shifts below $eta H$ cost $O(eta)$ in total.

After $d-1$ differences the derivative of the phase is a box integral of $f^((d))$ with volume between $(eta H)^(d-1)$ and $H^(d-1)$. It is monotone and has constant sign by §4. By (7) its modulus is between
$
               M^(-1) exp(R\/(2d)) quad "and" quad M^(-1)exp(2R\/d)<1\/2.
$
Indeed the main exponent is $R-(d-1)R\/d=R\/d$, and the loss from $eta$ is at most $R\/(4d)$.

For the resulting phase $F$ change sign if necessary. The increments $Delta_1 F$ are monotone between $lambda=M^(-1)exp(R\/(2d))$ and $1\/2$. Write $e(F(t))$ as the difference of consecutive summands divided by $e(Delta_1 F(t))-1$, leaving the last term aside. The reciprocal has constant real part and monotone imaginary part of size $O(1\/lambda)$. Summation by parts gives $D_(d-1)<<exp(-R\/(2d))$.

Iterating (23) yields $D_0 << eta^(1\/2^(d-1))$, with an absolute constant since the exponents of the successive constants sum to less than two. Now $R\/(d^2 2^d)>>sqrt(R)\/(log R)^2$, proving (6).

#pagebreak()

#set par(leading: .92em, spacing: 1.09em)
#set text(size: 13.1pt)
= 15. Cancellation over the primes

A stronger derivative estimate permits a shorter sum in (18). Write
$
          Omega=K(R^2 log R)^(1\/3), quad R=log Z.
$
Here $K$ is a sufficiently large constant. We will use trivial estimates only for primes with $log p<=Omega$.

#result[Lemma 7.][Fix $A,B,C>0$. With $K$ sufficiently large in terms of these constants, for $Omega<=L=log P<=C R^2$, $I subset [P,2P]$ an interval and $1<=h<=R^B$ integral,
$
                   sum_(p in I)e(h Z\/log p)<<P R^(-A). #h(1em) (24)
$]

Consider sums over integer $m in [M,2M]$, $P^(1\/10)\/2<=M<=2P$. Use either phase
$
 f(m)=frac(h Z,log(m n)), quad
 f(m)=h Z (frac(1,log(m n))-frac(1,log(m n'))),
$
with the products comparable to $P$. In the second case assume $R^(-E)<=abs(log(n'\/n))<=2$. Set $T=h Z\/L^2$ in the first case and $T=h Z abs(log(n'\/n))\/L^3$ in the second. For every $j>=1$ the modulus of the $j$th derivative lies between
$
             exp(-c j^2) T M^(-j) quad "and" quad exp(c j^2) T M^(-j).
$
Differentiate $1\/log(m n)=integral_0^infinity (m n)^(-u) dif u$. The rising factorial lies between $(j-1)! u$ and $(j-1)! u(1+u)^(j-1)$. In the difference the mean value theorem inserts $u abs(log(n'\/n))$ and an intermediate logarithm. The integrands have fixed sign. Integrating up to $1\/L$ gives the lower bound. For the upper bound use $(1+u)^(j-1)<=2^(j) (1+u^(j-1))$. Integrating against $u^a exp(-u L\/2)$, $a=1,2$, costs at most $L^(-a-1) exp(O(j log(j+1)))$, uniformly even for $j>L$.

For $T<c_0 M$ with $c_0$ small, $abs(f')<=1\/2$ and the first derivative test gives $O(M\/T)$. Otherwise $M<<T<=M^k$ with $k=max(2,ceil(log T\/log M))$. Thus #link("https://terrytao.wordpress.com/2015/02/07/254a-notes-5-bounding-exponential-sums-and-the-zeta-function/")[Tao, (3) and Theorem 2(ii)] applies with $N=M$, uniformly in $k$. On any subinterval the absolute sum divided by $M$ is
$
 << M^(-c\/k^2) <= exp(-c' min(L,L^3\/R^2)).
$
Indeed $log T=R+O_(B,C,E)(log R)$. In either case the normalized bound is $O(R^(-D))$ for any fixed $D$ by increasing $K$.

#pagebreak()

== A bilinear sum

Let $U_0=P^(1\/10)$ and split arithmetic functions into parts on indices at most $U_0$ and above it, marked by subscripts $<=$ and $>$. Write $star$ for Dirichlet convolution. The identity $log=Lambda star 1$ gives Vaughan’s decomposition
$
 Lambda=Lambda_(<=)+mu_(<=) star log
       -mu_(<=) star Lambda_(<=) star 1
       +Lambda_(>) star (mu_(>) star 1).
$
The first term vanishes on $I$. This identity follows by expanding the last term, using $mu star 1$ equal to the convolution identity, and cancelling the overlapping sums. In the next two, group the factors of index at most $U_0$ into $n<=U_0^2$. The third term has coefficients at $n$ bounded by $sum_(d divides n)Lambda(d)=log n$ in modulus. Partial summation on the second term removes the log on the long variable. Summing the first phase estimate of §15 over $n$ costs $O(P L^2 R^(-D))$.

For the last term divide into $O(L^2)$ dyadic rectangles with $m$ of size $M$, $n$ of size $H$, $M H asymp P$ and $M,H>=U_0\/2$. Retain $m n in I$. The two coefficient sequences $a_m,b_n$ satisfy
$
 sum_m abs(a_m)^2<<M L^2, quad sum_n abs(b_n)^2<< H L^3.
$
Here $abs(b_n)<=tau(n)$ and $tau(n)^2<=tau_4(n)$ by comparison on prime powers. Summing the fourfold divisor function gives the bound.

Cauchy–Schwarz in $m$ leaves, after expansion in $n,n'$, sums over intersections of intervals. Each $n$ has $O(1+H R^(-E))$ neighbours with $abs(log(n'\/n))<R^(-E)$. For these pairs use the trivial bound. For all others use the second phase estimate of §15. Since $2abs(b_n b_(n'))<=abs(b_n)^2+abs(b_(n'))^2$, the square of the absolute sum on the rectangle is
$
               << P^2 L^5 (H^(-1)+R^(-E)+R^(-D)).
$
Taking $D=E=2A+40$ absorbs the powers of $L$ and the sum over rectangles. Powers of primes of exponent at least two contribute $O(sqrt(P)L^2)$. Partial summation removes the prime weight $log p$ and proves Lemma 7. #qed

The estimate is uniform in subintervals. We will need this form because the location of the jump in each summand depends on the prime.

#pagebreak()

= 16. Truncation of the prime sum for the quotient

Put $u=log p$, $v=lr(\{Z\/u\})$, $delta_(s)(u)=(log u-s log(1-e^(-u)))\/u$. On a block in Lemma 7 the summand in $S_s\/rho$ is
$
 W_(s)(u,v)=frac(u e^(-u),(1-e^(-u))^s)
     exp(-u lr(\{v+delta_(s)(u)\})).
$
Its integral in $v$ over a period is $(1-1\/p)^(1-s)\/p$.

To average this function, first count the primes for which $v$ lies on a given arc. With $K$ large enough, on any subinterval the count differs from the uniform share of the prime count by $O(P R^(-50))$. Convolve the indicator of the arc enlarged by $R^(-50)$ at both ends with the Fejér kernel of order $floor(R^104)$. Its mass outside distance $R^(-50)$ is $O(R^(-54))$ by the sine quotient. Adding this error gives a majorant. Shrinking and subtracting gives a minorant. Each nonconstant coefficient has modulus at most one, so Lemma 7 with $A=160$, $B=105$ suffices.

Partition the $u$-interval into $O(R^16)$ cells of length at most $R^(-16)$. Freeze $u$ in each cell. The function $P W_s$ is bounded by $O(R^2)$ and has variation $O(R^2)$ in $v$. Away from its jump its derivative in $u$ is $O(R^4)$ and the jump position has bounded speed. The error from freezing off the moving jumps is therefore $O(R^(-12))$ after summation and division by $P$. The exceptional arcs have length $O(R^(-16))$ in each cell. By the count above their total cost is $O(R^2(R^(-16)+R^(16-50)))$. The same estimates cover the frozen means. Integrating against arc discrepancy gives a further $O(R^(16+2-50))$ for the frozen functions. This includes ties.

For $L_p>C R^2$ use (19). For $Omega<L_p<=C R^2$ sum the means just found, by Mertens’ theorem. All block errors together are $o(1)$. Let $x_s$ be the large solution of $(x_s-(s-1))\/log x_s=rho=e^Z$. For $S_1=U$, $S_2=V$ we obtain
$
 frac(S_(s)(x_s),rho)=log Z-log Omega+gamma+
 sum_(L_p<=Omega) W_(s)(L_p,lr(\{Z\/L_p\}))+o(1). #h(.7em) (25)
$
The braces denote fractional part, including zero at integers.

#pagebreak()

#set par(leading: .76em, spacing: .96em)
#set text(size: 12.6pt)
= 17. Pointwise bounds for $G(n)\/(g(n) log n)$

Use $Z=z(log n)$ from §10. Set
$
   Q(n)=frac(G(n),g(n) log n), quad
   B_0=frac(1,2) exp (gamma+sum_p frac(L_p,(p-1)^2)).
$
The series for $B_0$ converges absolutely.

#result[Theorem 8.][For $Omega=K(R^2 log R)^(1\/3)$ and a sufficiently large absolute constant $K$,
$
    log Q(n)=gamma-log 2-log Omega+sum_(L_p<=Omega)D_(p)(Z)+o(1). #h(.7em) (26)
$
In particular,
$
             frac(B_0+o(1),Omega)<=Q(n)<=frac(e^Omega,2 Omega)(1+o(1)).
$]

In (15) evaluate both bounds at the same price and restrict the prime sums to $L_p>Omega$. The proof of (25) gives $log Z-log Omega+gamma+o(1)$ on both sides. All smaller primes have maximizing exponents at least two, so their contribution to the log difference of the fractional optima is precisely $D_p$ at that log price.

At either crossing the log price differs from $Z$ by $O(exp(-c sqrt(Z)))$. The proof of (25) allows the cutoff $Omega$ to be held fixed for this change, by choosing $K$ with a factor of two to spare. The total change in the terms $D_p$ is $O(Omega e^Omega exp(-c sqrt(Z)))=o(1)$. Equation (12) at $t=0$ and $log log n=log Z+log 2+o(1)$ give (26).

By (17) we have
$
       frac(L_p,(p-1)^2)<=D_(p)(Z)<=frac(L_p,p-1).
$
The lower bound in Theorem 8 follows on summing. For the upper bound the prime number theorem with remainder gives
$
 sum_(p<=x)frac(log p,p-1)=log x-gamma+o(1).
$
Indeed summing $Lambda(m)\/m$ through $x$ gives the constant term from the Laurent expansion of $-zeta'\/zeta$ at 1 by partial summation. Completing the powers of primes up to $x$ costs $O(x^(-1\/2) log x)$. Taking $x=e^Omega$ proves the upper bound. #qed

In particular the error in (1) is $O((R^2 log R)^(1\/3))$. This estimate has a written proof. The formal proof below establishes the original rate in (1).

#pagebreak()

= 18. Lean statements of the order bounds

We give the scope of the Lean proof and describe the steps that differ from §§2–8. The files `OrderQuestions.lean` and `ComparisonQuestion.lean` state the problems using only Mathlib. Both suprema over finite orders are attained. The bounds below hold for sufficiently large arguments. The proof gives no numerical starting point.
$
 abs(frac(S_(s)(x),(x\/log x) log log x)-1)<=frac(1300,log log log x)
                    quad(s=1,2),
$
$
 abs(frac(log(G(n)\/g(n)),log log n)-1)<=frac(3000,log log log n).
$
The two limits in Theorem 2, the limit in Theorem 1 and the corresponding power formula are separate conclusions. The first two limits take $x$ real. The group comparison takes $n$ integral. The inequalities at each exponent retain equality at the cutoff.

== Elements of given order

Write $q$ for an exact prime power of $m$, so $q=p^a$ with $a=v_(p)(m)>0$. For permutations the sum of the $q$ is at most the number of letters. Indeed this sum is at most $m$ and is subadditive under taking a least common multiple. Apply this to the cycle lengths. Conversely disjoint cycles of the indicated lengths suffice.

For an integral matrix of order $m$ pass to the rationals and factor the characteristic polynomial into cyclotomic factors. The least common multiple of the root orders is $m$. Assign each $q>2$ to a factor with root order divisible by $q$. The degree of the factor is at least the product of the assigned $phi(q)$ and hence at least their sum, since each is at least two.

Conversely multiplication by a primitive $q$th root on its integral power basis gives a block of size $phi(q)$. Form the direct sum over $q>2$. If 2 alone is the exact power of two in $m$, negate the odd-order block sum. If there are no blocks, the identity and its negative handle $m=1,2$ in positive dimension. Pad by identity blocks as required. This proves the two budget conditions in §6 over the stated rings.

In either problem an arbitrary finite set of increments can be compressed to initial segments prime by prime without increasing cost. Its log value is unchanged. Each feasible choice uses only finitely many possible increments because the costs tend to infinity outside finite sets.

#pagebreak()

#set par(leading: .91em, spacing: 1.05em)
= 19. Bounding a complete level in Lean

For $rho=(x-s+1)\/log x$, put $Z=log rho$, $R=log Z$. We take $R>=4^100$ and require $R$ sufficiently large for the prime number theorem below. The elementary proof of the small-prime estimate in Lean uses finite differencing, a quadratic sieve weight and a dyadic sum. The upper bound on the contribution of $L_p<=R^3\/4$ after division by $rho$ is $512R\/log R$. We describe the complementary calculation, which uses two explicit comparison intervals in place of the implicit endpoints in §3.

Put $epsilon=e^(-4R)$ and $delta=1\/R$. The quantitative prime number theorem gives $abs(theta(t)-t)<=epsilon t$ for $log t>=R^3\/32$. Indeed the square root of $log t$ then exceeds any fixed multiple of $R$ eventually. For each integer $j>=2$ and $a<=b$ in this range, partial summation gives
$
 abs(sum_(a<p<=b)p^(j-1) log p-frac(b^j-a^j,j))<=3epsilon b^j .
$
Each boundary term and the integral contribute at most $epsilon b^j$ to the error.

Take $2<=j<=J=floor(16Z\/R^3)$ and $v=Z\/j$. Choose $a^j=rho epsilon$ and $b(q)^j=q rho v$ for $q=1-delta,1+3delta$. Taking logs gives
$
  R^3\/32<=(1-delta)v<=log a<=log b(q)<=(1+delta)v.
$
All primes in $(a,b(1-delta)]$ have exponent $j$. For the lower inequality use $p^j<=rho log p$. For the upper use $(j+1)log p>Z-4R+log a>Z+2R$, whereas $a_p log p<=Z+2R$. Every prime with exponent $j$ lies below or at $b(1+3delta)$, since for $p>a$,
$
           (1-1\/p)^(-s)<=1+delta, quad (1+delta)^2<=1+3delta.
$

Apply the preceding partial summation bound on each interval, using $8j epsilon<=delta$. Remove the log weight with the two bounds above. The primes through $a$ cost at most $a^j$ on that level. Thus its contribution lies between $(1-3delta)rho\/j$ and $(1+7delta)rho\/j$.

Summing these levels gives $R+O(log R)$ after normalization. The exponents above $J$ fall under the small-prime estimate. Those below two cost at most $32rho$ by the bound on $theta$. The resulting error around $R$ is at most $600R\/log R$. Conversion to the original parameter gives the bound in §18.

#pagebreak()

= 20. Rounding with two exponents

For the formal comparison of the groups, a bounded rounding loss suffices. The proof takes the least price $rho$ at which the full cost, including ties, exceeds $n$. It extends the strict selections to a maximal feasible subset of all selections at this price. Let $t$ be the unused budget divided by $rho$. For large prices, $0<=t<=4Z$, since an omitted tie has gain at most $4Z$. Indeed all selected powers are at most $64(rho^2+1)$ by $log^2 p<=2p$ and the cost formula.

For $j=floor(sqrt(Z))$ and $l=j,j+1$ let $l b_l=Z+log b_l$ with $Z\/l<=b_l<=Z\/l+1\/8$. Then $d=b_j-b_(j+1)$ lies between $1\/4$ and 3. Use primes in the two windows
$
 b_j+8epsilon<log p<=b_j+16epsilon,
$
$
 b_(j+1)-16epsilon<log p<=b_(j+1)-8epsilon ,
$
with $epsilon=Z^(-4)$ as in §19. Subtraction of the bounds for $theta$ at the endpoints supplies at least $16Z$ primes in either window. Their incremental costs divided by $rho$ are
$
           b_l exp(l(log p-b_l)+(i+1)log(1-1\/p)).
$
The log gains and normalized costs each differ from $b_l$ by at most $1\/Z$. The first row of increments is absent and the second present by the strict price inequalities. Add $k=floor(t\/(d+2\/Z))$ of the first and remove $k$ of the second. The normalized cost increase is at most $t$. The gain is at least $k(d-2\/Z)$ and the loss at most $d+2\/Z+4k\/Z<=68$.

The comparison in (15) uses the same exponent formula as §19 at a prescribed price. It suffices to keep primes through $rho$ below and include primes through $4rho Z$ above. The interval bounds hold for both cutoffs. Since $abs(log log n-R)<=12$, the losses of size 68 and the prime-sum bounds yield the second inequality in §18.

== Verification

In `NicolasProof.lean` the theorem `Nicolas.answer_comparison` uses the #link("https://github.com/TauCetiProject/TauCeti/blob/a02847bdf0813dc023556012e50e2688e974750e/TauCeti/NumberTheory/Chebyshev/DeLaValleePoussin.lean#L106-L127")[Tau Ceti prime number theorem] to close both proofs in Lean 4.37.1. Con-Ron, Con-Leche and Nanoda checked its export. Theorems 5, 6 and 8 have written proofs. The accompanying Lean guide gives the source revisions and replay commands.

#pagebreak()

#set par(leading: .76em, spacing: .96em)
= 21. Numerical checks and references

An integer dynamic program computes $g(n)$ and $G(n)$ simultaneously for all $n<=50 thin 000$, choosing at most one power per prime for each objective. It reproduces the 18 intervals in #link(N+"#page=28")[Nicolas’s appendix] on which $G(n)>46g(n)$. In the range $25 thin 000<=n<=50 thin 000$ the smallest and largest observed ratios are $7.08393$ and $39.31857$, rounded to five decimal places.

At $x=10^6$ one finds $U(x)=254159$ and $V(x)=326293$, respectively about 1.34 and 1.72 times the equivalent in Theorem 2. The exact sums at this cutoff illustrate the size of the lower-order terms.

A separate check constructs the changes in §7 at $Z=40^2,64^2,96^2$, testing both cost functions and six signed targets at each scale. For $Z=96^2$ the largest observed difference $T-v$ in (13) was below $5.63 dot 10^(-8)$. Only the proposed changes of exponent are needed for this computation.

The interval in §13 uses an Euler product. As a check, summing (16) directly over primes up to $10^6$ gives 0.041410689 before the tail, rounded to nine places. The numerical values play no role in the proofs of Theorems 1, 2, 5 and 6.

== References

#link("https://terrytao.wordpress.com/2015/02/07/254a-notes-5-bounding-exponential-sums-and-the-zeta-function/")[T. Tao, _254A, Notes 5: Bounding exponential sums and the zeta function_] (2015), (3) and Theorem 2(ii).

#link(N)[J.-L. Nicolas, _Comparaison des ordres maximaux dans les groupes_ $GL(n,ZZ)$ _et_ $S_n$], Acta Arithmetica 96 (2000), 175–203. See Theorem 2, Lemmas 6 and 10, and §6.

#link("https://doi.org/10.5802/jtnb.644")[M. Deléglise, J.-L. Nicolas and P. Zimmermann, _Landau’s function for one million billions_], Journal de Théorie des Nombres de Bordeaux 20 (2008), 625–671.

#link(arias)[J. Arias de Reyna, _Explicit van der Corput’s $d$-th derivative estimate_], arXiv:2407.02094v1 (2024), equation (2).

#link(bhp)[R. C. Baker, G. Harman and J. Pintz, _The difference between consecutive primes, II_], Proceedings of the London Mathematical Society 83 (2001), 532–562. The final displayed estimate gives the prime count used in §7.

#link(sha)[X. Shao, _Topics in analytic number theory_], Fall 2018, Theorem 5.6.

#link(mert)[J. D. Lichtman, _Mertens’ prime product formula, dissected_], Integers 21A (2021), A17, Theorem 1.1.

#link(ans)[A. Akbary, N. Ng and M. Shahabi, _Limiting distributions of the classical error terms of prime number theory_], Theorem 2.9, for the general background to §12.

#note[Working paper. Daniel Campagnoli directed the project. AI agents developed the arguments and wrote the paper and code.]
