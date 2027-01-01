#import "layout.typ": *
#set document(title: "Common values and prime divisors of two maximal orders", author: "Daniel Campagnoli", date: none)
#show: layout
#set text(size: 13pt)
#set par(leading: .83em, spacing: 1.02em)
#show math.equation.where(block: true): set block(above: .84em, below: .84em)
#let ZZ = $bb(Z)$
#let GL = math.op("GL")
#let li = math.op("li")
#let N = "https://www.impan.pl/shop/en/publication/transaction/download/product/82933"
#let GM = "https://arxiv.org/pdf/2405.20552v2#page=2"
#let OAI = "https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean"
#let sut = "https://math.mit.edu/~drew/schanuel/"
#paper-title([Common values and prime divisors \ of two maximal orders],author:[Daniel Campagnoli  #h(6pt)#text(size: 9pt)[#link("https://github.com/campers/ai-maths")[AI-generated mathematics, manuscript and Lean proofs]]])

#tag[Abstract.]Let $g(d)$ be the greatest order of a permutation of $d$ letters and $G(e)$ the greatest finite order in $GL_(e)(ZZ)$. We prove that infinitely many values of $G$ are twice a value of $g$, answering a question of Nicolas. An elementary covering argument gives a set of positive lower logarithmic density of prices at which the two maximizing integers have ratio two. At equal dimension $g(n)$ divides $G(n)$ on a set of density zero. For almost all $n$, at least $c sqrt(log n)$ distinct prime factors larger than $exp(c sqrt(log n))$ remain after cancellation. The proof uses a local estimate for $log(G(n)\/g(n))$.

= 1. Exact doubling at a common price

For a positive integer $m$ write $q parallel m$ for an exact prime power dividing $m$. Put
$
          c_0(m)=sum_(q parallel m) q, quad
          c_1(m)=sum_(q parallel m, q>2) phi(q).
$
The order criteria recorded by #link(N+"#page=2")[Nicolas, (1.3)–(1.4)] identify $g(d)$ and $G(e)$ as the largest integers of cost at most $d$ and $e$ respectively. Take positive dimensions throughout.

For $rho>0$, let $N_rho,N'_rho$ be the largest maximizers of
$
           rho log m-c_(i)(m), quad m>=1, quad i=0,1
$
respectively. In #link(N+"#page=8")[Proposition 2], Nicolas proved $2N_rho divides N'_rho$ for $rho>2\/log 2$. He asked whether equality holds for arbitrarily large prices.

#result[Theorem 1.][For all sufficiently large $T$,
$
 abs(lr(\{z in [0,T): N'_(exp z)=2 N_(exp z)\}))>=T\/250.
$
The bars denote length. In particular the ranges of $G$ and $2g$ have infinite intersection.]

#pagebreak()

= 2. Changes of prime exponent

At a prime $p$ the increase of the objective on raising the exponent from $h-1$ to $h$ is $rho log p$ minus the incremental cost. The increments are nondecreasing in cost. Include each for which the increase is nonnegative. This includes all ties, and only finitely many increments qualify. Thus the resulting product is the largest maximizer.

For permutations, successive costs at 2 are $2,2,4,8,dots$. For matrices they are $0,2,2,4,8,dots$. Hence the exponent of 2 increases by one. For each prime $p$, write
$
 L_p=log p, quad r_p=log(p\/(p-1)), quad
 b_p=log frac(p-1,L_p), quad q_p=r_p\/L_p .
$
For odd $p$ the thresholds in $rho$ for the two increments are
$
 F_(s)(p,h)=frac(p^(h-a)(p-1)^a,L_p), quad
 a=cases(s-1 & quad "if" h=1,s & quad "if" h>=2), quad s=1,2 .
$
For $h=1$ the first charge is $p$ and the second is $p-1$. Above this level the charges are the differences between successive prime powers or successive totients.

The matrix exponent is higher precisely when $z=log rho$ belongs to one of the intervals
$
 [b_p,b_p+r_p), quad
 [b_p-r_p+k L_p,b_p+k L_p), quad k=1,2,dots . #h(.6em) (1)
$
Since $2r_p<L_p$ the intervals are disjoint. Call membership in (1) a switch at $p$, and denote its indicator by $I_(p)(z)$. Then
$
                frac(N'_rho,N_rho)=2 product_(p>2) p^(I_(p)(z)). #h(1em) (2)
$

To estimate the length covered by the switches, extend the second family in (1) periodically to all $k in ZZ$, obtaining a set $E_p$. Keep the first interval separately. In an interval of length $T$, the periodic set has length $T q_p+O(r_p)$ by counting complete periods and at most two incomplete ones.

We will count the part of each $E_p$ outside $E_3$. The overlap with the intervals for 3 is needed because a direct sum of the upper bounds in §3 would exceed $T$.

#pagebreak()

= 3. Relative lengths of the prime switch intervals

#result[Lemma 2.][The relative lengths satisfy
$
  .35<q_3<=.37, quad sum_(p>=5)q_p<=.93, quad
  sum_(p>2^j)q_p<=frac(2.9,j-1\/2) quad(j>=7). #h(.6em) (3)
$]

The first inequalities follow by bounding $log 3$ and $log 2$. For the others use
$
                  q_p<=frac(1,(p-1) log p).
$
For primes $5<=p<=128$, set
$
        a(p)=1+floor(frac(800000000,69(p-1)floor(log_2(p^8)))).
$
Since $log 2>.69$ and $8 log p>=floor(log_2(p^8)) log 2$, one has $q_p<=10^(-6)a(p)$. Summing gives $475923$ in millionths. It suffices to check the upper bound $480000$.

For a dyadic block write $P=2^j$. Every prime in $(P,2P]$ divides the central binomial coefficient $binom(2P,P)<=2^(2P)$. Taking logs gives
$
    sum_(P<p<=2P)L_p<= 2P log 2.
$
Since $p-1>=P$ and $L_p>=j log 2$ on this block,
$
 sum_(P<p<=2P)q_p<=frac(2, j^2 log 2)
 <=2.9 (frac(1,j-1\/2)-frac(1,j+1\/2)).
$
The last inequality follows from $2\/log 2<2.9$. Summing the telescoping bound proves the last assertion of (3). Starting at $j=7$ and adding the finite sum gives
$
               sum_(p>=5)q_p<=.48+29\/65<.93.
$
This proves Lemma 2. #qed

Only finitely many primes are relevant through log price $T$. In fact $p-1<=e^T log p$ is necessary for a switch, so $L_p<=4T$ for $T>=16$. The length of (1) inside $[0,T)$ is bounded by
$
        (T\/L_p+4)r_p<=17T q_p . #h(1em) (4)
$
This last bound will be used only above a fixed cutoff.

#pagebreak()

= 4. A three-translate bound for the exceptional set

Fix $p>=5$. By unique factorization $L_p\/L_3$ is irrational. The density of the multiples of an irrational number modulo one supplies integers $m,n$ satisfying
$
               .33 L_3<m L_p+n L_3<.34 L_3.
$
For every real $z$, at least one of the three points
$
                       z, quad z+m L_p, quad z+2m L_p
$
belongs to $E_3$. Indeed the three gaps on the circle of length $L_3$ are all shorter than $.35 L_3<r_3$.

Let $A=([0,T) inter E_p) without E_3$. The translates of $A$ by $0,-m L_p,-2m L_p$ are subsets of $E_p$ and have multiplicity at most two. Their union lies in an interval of length $T+O_(p)(1)$. Thus $3abs(A)<=2T q_p+O_(p)(1)$. Adding the first interval in (1) changes only the constant.

Count all of $E_3$ within $[0,T)$ and the separate first interval at 3. Use the preceding estimate for $5<=p<=2^12000$. Above this fixed cutoff use (4). By (3) the total length covered is at most
$
 (.37+frac(2,3) dot .93+frac(17 dot 2.9,12000-1\/2))T+O(1)
 <=.995T+O(1).
$
The constants may be very large. The complementary length is at least $T\/250$ for all sufficiently large $T$. By (2), equality $N'_rho=2N_rho$ holds throughout this complement.

At its own cost a maximizing integer is the largest feasible integer, since any larger integer of no greater cost strictly improves the objective. Both maximizing integers tend to infinity with the price, since eventually each is divisible by any prescribed prime. Hence at the prices above, for $d=c_0(N_rho)$ and $e=c_1(N'_rho)$,
$
                     G(e)=N'_rho=2 N_rho=2g(d).
$
This proves Theorem 1. #qed

The proof uses only irrationality of the ratio of two prime logarithms. A stronger input evaluates the limiting frequency and gives further multiples.

#pagebreak()

= 5. The quotient at a common price

In this section we use #link(OAI)[OpenAI’s theorem on algebraic independence of prime logarithms]. Its consequence here is rational linear independence of $1\/L_p$ over each finite set of distinct primes. Multiplying a putative relation by the product of the logarithms gives a polynomial with distinct monomials, so all its coefficients vanish.

#result[Theorem 3.][Assume rational linear independence of the reciprocals $1\/L_p$ for odd primes. Sample $z$ uniformly in $[0,T)$ and put $rho=e^z$. The law of $N'_rho\/(2N_rho)$ converges in total variation to the random product
$
      V=product_(p>2)p^(J_p), quad Pr(J_p=1)=q_p, quad Pr(J_p=0)=1-q_p,
$
where the $J_p$ are independent. For every positive odd squarefree $a$,
$
 Pr(V=a)=kappa product_(p divides a)frac(q_p,1-q_p), quad kappa=product_(p>2)(1-q_p)>0.
$
In particular the ranges of $G$ and $2a g$ have infinite intersection.]

For finitely many primes the coordinates $z\/L_p$ modulo one tend jointly to uniform measure by the continuous Kronecker–Weyl theorem. Equivalently, every nontrivial character has average tending to zero by direct integration. Formula (1) differs from the periodic rule on only a bounded initial interval at each fixed prime. Interval boundaries have measure zero. The finite joint distributions therefore converge to the indicated product.

By (4), the probability that any prime above $P$ switches is at most $17sum_(p>P) q_p$ for $T>=16$. In the limiting product it is at most $sum_(p>P) q_p$. These bounds tend to zero by (3). Truncation first at fixed $P$ and then letting $P$ grow proves convergence in total variation. It also shows that $V$ is finite almost surely.

The formula for $Pr(V=a)$ follows by independence. The product defining $kappa$ is positive because the sum of the $q_p$ converges. Every specified $a$ therefore occurs at arbitrarily large prices. Apply the final paragraph of §4. #qed

A numerical enclosure gives $kappa=0.32819$ with absolute error below $2.18 dot 10^(-6)$. Section 19 gives the computation. The proof of Theorem 1 in §4 is independent of both inputs.

#pagebreak()

= 6. Large prime factors of the quotient

The logarithm of the integer $V$ in Theorem 3 has infinite expectation. More precisely, as $x$ tends to infinity,
$
                        Pr(log V>x) tilde.op 1\/x . #h(1em) (5)
$
By the prime number theorem and partial summation,
$
                sum_(L_p>x)q_p tilde.op 1\/x.
$
The probability of at least one such selected prime gives the lower bound, since the sum of the pair probabilities is $O(1\/x^2)$ by independence.

For the upper bound fix $0<epsilon<1-delta<1$. A prime with $L_p>(1-delta)x$ is selected with probability at most $(1+o(1))\/((1-delta)x)$ after summing over primes. The probability of selecting at least two with $L_p>epsilon x$ is $O_(epsilon)(x^(-2))$. Outside these events the terms with $L_p<=epsilon x$ must contribute at least $delta x$. Their sum has mean $O(log x)$ and variance $O(epsilon x)$ by the prime number theorem and independence. Chebyshev’s inequality gives an upper bound of order $epsilon\/(delta^2 x)$ with absolute constant for all sufficiently large $x$. Multiply by $x$, let $x$ tend to infinity and then let $epsilon$ and $delta$ tend to zero in that order. This proves (5).

== Truncated mean of the logarithmic quotient

The divergent first moment can also be seen directly. For the original quotient one has
$
  frac(1,T) integral_0^T log frac(N'_(exp z),2N_(exp z)) dif z
                        = log T + O(1). #h(1em) (6)
$
For $L_p<=T$, the total length in (1) through $T$ is $T q_p+O(r_p)$. The initial delay removes only boundedly many periods since $b_p=O(L_p)$. Multiply by $L_p$ and sum. The contribution to (6) is
$
 sum_(2<p<=e^T)r_p+O (frac(1,T)sum_(p<=e^T)L_p r_p)=log T+O(1)
$
by Mertens’ theorem and the Chebyshev bound. The remaining active primes have $T<L_p<=4T$. Their contribution is $O(1)$ by (4) and Mertens’ theorem. This argument for (6) uses no independence.

#pagebreak()

= 7. Common values of $g$ and $G$

Nicolas also asked whether $g$ and $G$ share infinitely many values. At a price
$
                rho_j=2^j\/log 2, quad j>=2,
$
the possible exponents of 2 for the permutation problem are $j,j+1$ and those for the matrix problem are $j+1,j+2$. No odd prime ties, since $log p\/log 2$ is irrational for every odd prime.

If no odd prime switches at $rho_j$, choose exponent $j+1$ on both sides. This gives a common value $N_(rho_j)$ at the respective costs. Taking the two extremes also gives a ratio of four. Different successful $j$ give different common values by the valuation at 2. The calculation in §13 finds 332 such prices. Sections 14 and 18 add eighteen common values.

Theorem 3 gives no density on this discrete sequence. For dyadic prices assume rational independence of $1\/L_p$ for all primes, including 2. Then $1$ and the ratios $log 2\/log p$ for odd $p$ are rationally independent, giving the same independent limit on finite sets. The uniform tail bound (4) is a length estimate. Counting the points of a discrete sequence on very short arcs requires additional control.

== Comparison of the prime sums $S_0$ and $S_1$

For large $x$ define, as in #link(N+"#page=20")[Nicolas, (5.20)–(5.23)],
$
 S_(s)(x)=sum_(p<=x) p^(a_(s,p)-1), quad
 a_(s,p)=floor(frac(log((x-s+1)\/log x)+log L_p+s r_p,L_p)).
$
Here $s=1,2$, $U=S_1$, $V_0=S_2$. Let $t_j,t'_j$ be the large solutions of
$
           t_j\/log t_j=rho_j=(t'_j-1)\/log t'_j .
$
On $[t_j,t'_j)$ the exponents at 2 are equal. For odd $p<=x$ both exponents are positive and the second is no smaller since $p\/(p-1)>=x\/(x-1)$. If it is larger, some $h>=2$ satisfies
$
            F_2(p,h)<=(x-1)\/log x<rho_j<=x\/log x<F_1(p,h).
$
Thus the absence of odd switches above the first level at $rho_j$ implies $U=V_0$ throughout this interval. Its length is strictly between one and two for large $j$, by differentiating $x-rho_j log x$. The tests include equality at $2^32768$ and its successor. Infinite repetition remains open.

#pagebreak()

= 8. Prime factors at equal dimension

We now impose $d=e=n$. Write
$
            d_n=gcd(G(n),g(n)), quad a=G(n)\/d_n, quad b=g(n)\/d_n .
$
#link("https://www.numdam.org/article/BSMF_1969__97__129_0.pdf#page=18")[Nicolas, Property 7 (1969)] counts the primes dividing $g(n)$. Here we count those left after cancellation. We use the rounding bound in _Maximal orders of integral matrices and permutations_ (M), §7. No logarithm independence result is needed.

#result[Theorem 4.][For all sufficiently large $n$, $b$ is odd and squarefree, the odd part of $a$ is squarefree, and $8$ does not divide $a$. For some absolute $c>0$ every prime factor of $b$ exceeds $exp(c sqrt(log n))$, and
$
    log d_n tilde.op sqrt(n log n), quad
    log(a b) << n^(1\/4) exp(-c sqrt(log n)).
$
Moreover
$
    #math.op("card") lr(\{n<=N:g(n) divides G(n)\}) << N exp(-c sqrt(log N)). #h(.6em) (7)
$]

#result[Theorem 5.][For some $c>0$ and all $n$ outside a set of natural density zero,
$
  #math.op("card") lr(\{p>exp(c sqrt(log n)):p divides a b\})>=c sqrt(log n),
$
$
                        min(a,b)>=n^c .
$]

Both the numerator and the denominator can therefore be large even though their ratio is $(log n)^(1+o(1))$. Theorem 5 counts distinct primes in their union. It gives no fixed proportion on each side.

== A common reference price

On $N<=n<2N$ put $Z=(log N)\/2$, $R=log Z$, $X=sqrt(N log N)$. For any $y in [n,n+1)$ choose $x$ by $li(x^2)=y$ and set
$
                rho=x\/log x, quad z=log rho=Z+O(log Z).
$
Here $x$ is comparable to $X$, and $dif z\/dif log y=1\/2+O(1\/Z)$. A set of length $l$ in this variable corresponds to a set of $y$ of length $O(N l)$. We work throughout each full unit interval to transfer estimates to integer dimensions.

#pagebreak()

= 9. Location of prime powers with unequal exponents

Let $H_(i)(rho)$ be the maximum of $rho log m-c_(i)(m)$, put $H=H_1-H_0$ and define
$
 D(z)=e^(-z) H(e^z), quad S(z)=log(N'_(exp z)\/N_(exp z)).
$
Each increment contributes to $H$ the nonnegative, nondecreasing function
$
    (rho L_p-Delta_1(p,h))_+-(rho L_p-Delta_0(p,h))_+ ,
$
where $Delta_i$ is its cost in problem $i$. Consequently
$
                  H'(rho)=S(z), quad D'(z)=S(z)-D(z) #h(1em) (8)
$
off the finitely many breakpoints in a compact interval. Both identities also hold on restricting the sums to a subset of primes.

For each budget take the first price $rho_i$ at which including all ties exceeds the budget. By M, §§6–10, for some $sigma>0$ and $epsilon=exp(-sigma sqrt(Z))$,
$
 abs(log rho_i-z)<=epsilon, quad
 0<=frac(n+H_(i)(rho_i),rho_i)-log g_(i)(n)<=epsilon, #h(.7em) (9)
$
with $g_0=g,g_1=G$. The second difference equals the unused cost of the maximizing integer divided by $rho_i$, plus
$
        sum_"changed increments" abs(L_p-Delta_(i)(p,h)\/rho_i),
$
where the comparison is with the largest maximizer at price $rho_i$. Each term is nonnegative. Thus an actual decision can differ from the one at $rho$ only within $O(epsilon)$ of a log threshold, since $L_p>=log 2$.

For odd $p$, $F_2(p,h+1)\/F_1(p,h)>=4\/3$ even at $h=1$. Hence
$
         d_p=v_(p)(G(n))-v_(p)(g(n)) in lr(\{-1,0,1\}).
$
If $d_p=-1$, the lower threshold must be missed and the higher one met, so $r_p=O(epsilon)$. At 2 the two lists agree after a shift of one and late charges double, giving $d_2 in lr(\{0,1,2\})$. This proves the prime restrictions in Theorem 4.

Only $O(Z)$ levels are active and $p<<X$. Each $h>=2$ has at most one odd switch at a given price, since for $v>=3$,
$
 frac(F_2(v+1,h),F_1(v,h))=frac(v,v-1)(1+1\/v)^(h-2)frac(log v,log(v+1))>1.
$

#pagebreak()

== Uniform estimates

At $h=1$ the two roots are less than two apart for large prices by differentiation. Thus $S=O(Z^2)$ by (2). Also $D(z)=(1+o(1))R$ uniformly on bounded enlargements of this interval, by the two prime-sum bounds in M, §8. Evaluating the upper and lower bounds for the ratio at the two prices of (9), and using (8) to move both to $z$, gives
$
 M(n):=log(G(n)\/g(n))=D(z)+O(Z^2 epsilon). #h(1em) (10)
$

We need to bound both rounding losses at the same price $rho_0$. Write
$
 E_(i)(rho)=frac(n+H_(i)(rho),rho)-log g_(i)(n).
$
Subtracting gives the exact identity
$
 E_1(rho_0)=E_0(rho_0)+D(log rho_0)-M(n).
$
By (8) and the bounds on $S$ and $D$, the change in $D$ between $z$ and $log rho_0$ is $O(Z^2 epsilon)$. Equations (9) and (10) therefore give $0<=E_1(rho_0)<<Z^2 epsilon$. Decreasing $sigma$ absorbs this factor, so both losses are at most $epsilon$ at $rho_0$.

For fixed $s,h$, the derivative of $log F_(s)(v,h)$ in $v$ is at least $c\/X$ for $3<=v<=C X$. Thus if $k$ choices differ at that level, the sum of their distances from the log price is at least $c' k(k-1)\/X$. The loss identity bounds that sum by $O(epsilon)$. At most $O(1+sqrt(X epsilon))$ decisions differ per level in either problem. The two price maximizers themselves differ at $O(Z)$ primes. Charging $O(Z)$ per decision proves
$
             log(a b)<<Z^2(1+sqrt(X epsilon)).
$
This gives the claimed bound after decreasing $c$. Since $log g(n) tilde.op sqrt(n log n)$ by the prime number theorem and M, §6, it also proves the equivalent for $log d_n$.

#pagebreak()

= 10. Divisibility of $G(n)$ by $g(n)$

Let $Y=exp(sigma sqrt(Z)\/8)$. Remove neighbourhoods of radius $C epsilon$ of the log thresholds for $p<=Y$, with $C$ as required in §9. There are $O(Y)$ thresholds in the given bounded interval since each prime has boundedly many. On a remaining component the small-prime part of the actual ratio is a fixed integer $A$ equal to the small-prime part of $N'_rho\/N_rho$. The contribution of these primes to $H$ is $rho log A+C_1$ throughout the component.

At any point where no primes greater than $Y$ differ in the actual quotient, (10) gives
$
                    H_(p>Y)(rho)=-C_1+O(rho Z^2 epsilon).
$
Between two such events in the component, this part of $H$ increases by at most $O(rho Z^2 epsilon)$. Yet every prime between the corresponding permutation cutoffs $x_1$ and $x_2$ contributes a full unit at the first level, apart from at most two incomplete crossings at the lower end. Indeed the first matrix cutoff there is below $x_1+2$. All other increments are nondecreasing. Thus
$
                  pi(x_2)-pi(x_1)<<1+rho Z^2 epsilon.
$
The prime number theorem with remainder bounds the distance between the two log prices by $O(exp(-sigma sqrt(Z)\/2))$ on taking $sigma$ small enough. Sum over the $O(Y)$ components and add the removed lengths. The fraction of dimensions is $O(exp(-c sqrt(Z)))$ by the change of variable in §8.

If $b=1$ then $a=G(n)\/g(n)=(log n)^(1+o(1))<Y$. Summing over dyadic blocks proves (7) and completes Theorem 4. #qed

== Fixed ratios across dimensions

For a fixed ratio $G(e)\/g(d)$ along unbounded pairs, $d,e$ both tend to infinity. At each crossing price with first cutoff $x_i$, the log maximum is $x_i+O(x_i exp(-c sqrt(log x_i)))$ by the prime number theorem. Higher powers add $O(sqrt(x_i)log x_i)$ and the crossing increment costs $O(log x_i)$ in log value.

The logs differ by a constant, so $x_1\/x_0=1+O(exp(-c sqrt(log d)))$ and likewise for the price ratio. At each fixed odd prime the log thresholds differ by $r_p>0$. Thus §9 forces the valuation difference to be 0 or 1, and at 2 it lies in $lr(\{0,1,2\})$. Hence the ratio is $2^u q$ with $0<=u<=2$ and $q$ odd and squarefree.

#pagebreak()

= 11. Local differences of $M(n)$

Although $M(n) tilde.op log log n$, its typical forward difference on the scales below is negative.

#result[Theorem 6.][Fix $0<alpha<=1\/2$ and $k>0$, requiring $100k<sigma$ if $alpha=1\/2$. Set $K=k Z^alpha$ with $Z=(log N)\/2$. For all but $o(N)$ integers $N<=n<2N$,
$
  frac(M(m)-M(n),log(m\/n) log log n)=-frac(alpha,2)+o(1) #h(.8em) (11)
$
uniformly for $e^(-2K)<=abs(log(m\/n))<=e^(-K)$.]

It suffices to prove, off a set of initial $z$ of length $o(1)$,
$
  frac(D(z')-D(z),z'-z)=(-alpha+o(1))R, quad
  e^(-2K)\/4<=abs(z'-z)<=2e^(-K). #h(.6em) (12)
$
Indeed $z'-z=(1\/2+o(1))log(m\/n)$ for any choices of points in the unit intervals at $m,n$. The error in (10) is $o(e^(-2K))$. If an integer fails (11), its whole unit interval fails (12) with a slightly smaller tolerance.

In (8), $D=(1+o(1))R$ uniformly. We will compute the mean of $S$ between $z$ and $z'$. For any group of primes, an upper bound for its part of $D$ on our log-price interval enlarged by one bounds the integral of its part of $S$ there, up to an absolute factor, by (8).

== Primes with $L_p<=K\/2$

Outside a set of length $O(e^(-K\/2))$ the small-prime part of $S$ is constant within distance $2e^(-K)$ by counting thresholds. Its value is $o(R)$ in measure.

For $L_p<=C R^2$ with $C>0$ fixed, M, (15) bounds their part of $D$ by the restricted $V_0(X_1)\/rho$, where $(X_1-1)\/log X_1=rho$. Write $r=log log rho tilde.op R$ and $d=floor((log r)\/(2 log 2))$. Up to $L_p<=5r\/d$ sum the bound $O(L_p\/p)$ in M, (3), giving $O(r\/d)$. For each remaining block $P<p<=2P$ with $L=log P$, M, Lemma 4 gives $O(P\/L^2)$ primes per arc of length $1\/L$. In successive arcs starting at zero, M, (3) bounds the summand by $O((L\/P)e^(-j))$ for $j>=0$. This costs $O(1\/L)$ per block and $O(log R)$ in all.

Thus the integral of this part of $S$ is $O(R\/log R)$. Every switch at $L_p>C R^2$ contributes more than $C R^2$ to $S$, whose full integral is $O(R)$. Such switches occupy length $O(1\/R)$. Markov’s inequality proves the assertion.

#pagebreak()

== Primes with $K\/2<L_p<=16K$

The part of $D$ from this band is $O(1)$. Indeed the upper prime sum on the band uses exponents $h$ comparable to $Z\/K$. Each complete level contributes $O(1\/h)$ after normalization by M, §3, since $K$ exceeds any fixed multiple of $R^2$ eventually. This bounds partial levels as well. The integral of this part of $S$ is therefore $O(1)$.

Outside a set of length $O(1\/sqrt(R))$, its mean over every interval in (12) is at most $sqrt(R)$. To see this, take a finite family of intervals with larger mean. Choose a longest remaining interval successively, discarding all intervals it meets. The triples of the disjoint choices cover the union. Its length is thus bounded by three times the integral divided by $sqrt(R)$. Slightly enlarge intervals with a strict inequality and use compact approximation to pass to the entire family.

== Primes with $L_p>16K$

For $z_1<z_2$ as in (12) put $rho_i=e^(z_i)$, $Delta=z_2-z_1$. Consider the growth of $H$ between these prices. At level $h$, a fully crossed prime contributes the marginal saving 1 for $h=1$ and $(p-1)p^(h-2)$ otherwise. A partially crossed prime contributes between zero and this amount.

Write $b_(h)(z)$ for the large solution of $h b-log b=z$ and $v_i=exp(b_(h)(z_i))$. The two real threshold roots at each endpoint differ from $v_i$ by $O(1)$, since the log correction is $O(1\/v_i)$ and the derivative in the log variable is $h-1\/b+O(1\/v_i)$. On any level meeting this band we have $b_(h)(z_1)>=16K-o(1)$. Since $b'_h=1\/(h-1\/b_h)$,
$
 v_2-v_1=(1+o(1))v_1 Delta\/h, quad
 frac(v_2-v_1,v_1^(.8)) >> e^(1.2K)\/Z .
$
By #link(GM)[Guth and Maynard, Corollary 1.3], the prime count between these endpoints, even with bounded changes, is uniformly
$
                       (1+o(1))frac(v_2-v_1,log v_1).
$
For lengths exceeding $v_1^(.99)$ divide into comparable pieces of length about $v_1^(.9)$. The full interval has length $o(v_1)$.

#pagebreak()

Each saving here is $(1+o(1))v_1^(h-1)$ because $h log(v_2\/v_1)=O(Delta)$. Using $v_1^h=rho_1 b_(h)(z_1)$ and $rho_2-rho_1 tilde.op rho_1 Delta$, the contribution to the difference quotient of $H$ from a complete level is $(1+o(1))\/h$. This is also an upper bound for a truncated level. All levels through $Z\/(32K)$ are complete and none above $Z\/(8K)$ occur. Both harmonic sums equal $(1-alpha)R+O(1)$.

This difference quotient is the mean of the large part of $S$ with weight $e^z$. By positivity, removing the weight changes it by a relative $o(1)$. Combining the three ranges gives (12) by (8) and proves Theorem 6. #qed

= 12. Prime counts outside the excluded intervals

Take $alpha=1\/2$. The following exclusions in the log-price interval have total length $o(1)$.

- Exclude failures of (12) with tolerance $R\/8$ on its slope, and points where the part of $S$ from $L_p<=K\/2$ exceeds $R$.
- Exclude distances at most $2e^(-K)$ from thresholds for $L_p<=K\/2$.
- Exclude distances at most $C epsilon$ from thresholds for $L_p<=16K$, with $C$ as in §9. Also exclude points with a switch for $K\/2<L_p<=16K$.

The first two bounds follow from §11. The last exclusion costs $O(e^(16K)epsilon+R\/K)$ by counting thresholds and integrating $S$. At retained points all actual differences with $L_p<=16K$ come from $L_p<=K\/2$. Their combined log contribution $A$ lies between zero and $R$ and is the same for any two retained points within distance $e^(-K)$.

If $L_p>16K$ and $d_p!=0$, one increment $h$ differs. By (9) the log price is between the two log thresholds up to $O(epsilon)$, even if the decisions are reversed. Hence
$
      abs(h L_p-log L_p-z)<<e^(-16K)+epsilon, quad
      L_p=b_(h)(z)+O(e^(-15K)),
$
$
                   h<=J=ceil(Z\/(8K)).
$
Let $c_h$ be the sum of the signs $d_p$ of these large primes at level $h$. The vector of integer counts may retain cancellations within a level.

#pagebreak()

Suppose at most $lambda K$ large primes differ, with $lambda$ to be chosen. For this vector the approximation in (10) gives
$
 sum_(h<=J)abs(c_h)<=lambda K, quad B(z)=sum_(h<=J)c_h b_(h)(z),
$
$
                  D(z)=A+B(z)+O(e^(-10K)). #h(1em) (13)
$
On an interval of length $e^(-K)$ containing one such retained point, keep the same vector in the definition of $B$. At the point we have $B=O(R)$ since $A<=R$. The crude derivative bound $abs(B')=O(K)$ gives $B=O(R)$ throughout this interval. The defining equation for $b_h$ gives
$
 b'_h-frac(b_h,z)=frac(1,h(h b_h-1))-frac(log b_h,h z)
           =O (frac(R,h Z)).
$
Thus $abs(B') << (R+K R)\/Z=o(R)$. If two retained points in that interval have the same vector and are separated by at least $e^(-2K)$, subtract (13) at those two points. The constant $A$ cancels and the resulting slope is $o(R)$. This contradicts (12). Consequently the set for each vector inside this interval has diameter at most $e^(-2K)$.

Separate positive and negative counts and put $m=floor(lambda K)$. The number of possible vectors is at most
$
        binom(2J+m,m)<=(frac(e(2J+m),m))^m .
$
Since $J\/K$ stays bounded at fixed $k$, the logarithm divided by $K$ has upper limit at most
$
               lambda log (e(1+1\/(4k^2 lambda))).
$
Choose $lambda>0$ sufficiently small that this is below $1\/2$.

Cover the bounded log-price interval by $O(e^K)$ intervals of length $e^(-K)$. The total length for the retained points in question is $O(e^K e^(K\/2)e^(-2K))=o(1)$. Adding the excluded lengths and transferring back to dimensions proves that more than $lambda K$ large primes differ outside $o(N)$ dimensions on this block. There $log(a b)>=16 lambda K^2$ while $abs(log(a\/b))=O(R)$. This proves both assertions of Theorem 5 after summing dyadic blocks. #qed

#pagebreak()

= 13. Exact orders at selected prices

At $rho=700$ the printed example on #link(N+"#page=8")[p. 182 of Nicolas] gives $2^10$ in $N_rho$. The cutoff gives $2^9$, since $256<700log 2<512$. The matrix order has exponent 10. Both lists contain 796 primes through 6101. Comparing all increments gives
$
           G(2 thin 268 thin 016)=2g(2 thin 269 thin 687).
$
Thus the example still illustrates the equality.

At the prices of §7 one can test for an odd switch without listing the primes through the first cutoff. At each level $h$ the functions $F_(s)(v,h)$ are strictly increasing for $v>=3$. Locate both roots by interval comparisons at integer endpoints. By §9 at most one integer can intervene for $h>=2$ at a common price. For $h=1$ use the two first cutoffs. Eliminate candidates only by a proper divisor or a witness to failure of Fermat’s congruence. A surviving candidate must be proved prime to certify a switch.

Among $4<=j<=1024$ we found 332 prices with no odd switch and 689 with a prime witness. The first successful indices are $7,14,20,21,23,25,26,31$. For $j=2^k-k$, $t_j=2^(2^k)$ is an integer. A second calculation uses different brackets. To include every possible switch on the window it tests the permutation price $rho_j$ against the larger matrix price $(t_j+1)\/log t_j$. The actual matrix price stays below $rho_j$.

#align(center)[#table(
 columns: (auto,auto), stroke: (x,y)=>if y==0 {(bottom:.55pt+rule)} else {none},
 inset:(x:13pt,y:4pt),align:(left,left),
 [*$k$*],[*Remaining pairs $(p,h)$*],
 [4],[$(65537,1)$],
 [5, 7, 8],[$(3,18)$, $(19,29)$, $(7,89)$ respectively],
 [11],[$(3,1286)$ and $(5,878)$],
 [6, 9, 10, 12, 13, 14, 15],[None],
)]

The first and last rows give $U=V_0$ throughout the corresponding windows by §7. They include $t_j$ and $t_j+1$ in each case.

At equal dimensions the integer program through $200 thin 000$ gives 7680 divisibility hits from 2 onwards. At $199 thin 659$ the reduced numerator is $2 dot 3^2 dot 1637 dot 1663$. At $199 thin 995$ the denominator is $2 dot 29 dot 1621$. The restrictions in Theorem 4 are eventual.

#pagebreak()

= 14. Common orders with a first-power switch

At the prices of §7 the absence of switches is stronger than necessary. A maximizer at a price is optimal at its own cost. The converse can fail.

#result[Proposition 7.][Let $j>=4$. If no odd prime switches at an exponent $h>=2$ at $rho_j$, there is a value common to $g$ and $G$ with valuation $j+1$ at 2. If there is a switch at the first exponent, there are at least two such values.]

The case of no switches is §7. A first-power switch requires
$
                   p-1<rho_j log p<p.
$
There is at most one. In fact $v-rho_j log v$ has derivative larger than $1\/2$ for $v>=t_j$ since $t_j>e^2$. Hence the two cutoffs are less than two apart. Write $m$ for the permutation optimizer with exponent $j+1$ at 2. The corresponding matrix optimizer with that exponent is $m p$.

In the matrix objective the loss at $m$ from the maximum is $rho_j log p-(p-1)<1$. Removing any odd increment selected in $m$ loses at least one since it was already profitable at the higher permutation charge, with integer saving at least one. At 2 the last selected charge in $m$ for matrices is $2^(j-1)$, so removing it also loses at least one. Losses relative to the maximum add. A larger integer at no higher cost would need a removal, yet improve the objective. Thus $G(c_1(m))=m$.

In the permutation objective the loss at $m p$ is $p-rho_j log p<1$. Any omitted odd increment already failed at the lower matrix charge. Adding it loses at least one. At 2 the next permutation charge is $2^(j+1)$. A larger integer needs an addition, so $g(c_0(m p))=m p$. This proves both claims. #qed

== Ten common orders from five first-power switches

In §13 five indices have a first-power switch alone, at $j=4,12,18,80,418$. They give ten distinct orders in addition to the 332. For $j=4$ direct integer optimization confirms
$
 g(1487)=G(1426)=m, quad g(1596)=G(1534)=109m .
$

#pagebreak()

= 15. A growing prime cutoff on the dyadic prices

Choose $j$ uniformly among the integers in $[J,2J)$. Under the independence hypothesis of §7 the probabilities on each fixed list of odd primes converge to those of §5. To let the list grow one must control the unweighted count of visits to very short arcs.

#result[Theorem 8.][Take $eta=1\/303$. For sufficiently large powers of two $P<=J^eta$, the expected number of odd switches at $rho_j$ in $[P,2P)$ is $O(1\/(log P)^2)$. Under the independence hypothesis of §7 the product of all odd switching primes through $J^eta$ converges in total variation to the product in Theorem 3.]

The second assertion follows from the first by summing powers of two above a fixed $M$, with error $O(1\/log M)$, and applying §7 to the finite projection through $M$. The limiting product has a tail of the same order by Lemma 2. We prove the first assertion without a joint independence hypothesis.

== Rational points near an exponential curve

Let $P$ be a power of two and $L=log P$. Fix $c>0$ and take $e^(c sqrt(L))<=B<=P$. For integers $a,b,m$ consider the points
$
   u=a\/b-log_2 P, quad v=m\/P, quad abs(v-2^u)<=P^(-A),
$
with $B<=b<2B$, $gcd(a,b)=1$ and $P<=m<2P$. Put $d=ceil(32 L\/log B)$. For an absolute sufficiently large $A$, their number is
$
                       O(B^(3\/4)d^2).
$
The starting threshold for $P$ may depend on $c$. The separation of the two height bounds matters here. For a general estimate in terms of a common height see #link("https://arxiv.org/pdf/1608.04547v1#page=2")[Habegger, Corollary 3].

To prove the estimate, the first coordinates are in $[-1,2]$, distinct and separated by at least $(2B)^(-2)$. Split this interval into pieces of length at most $B^(-3\/4)$ and consider the evaluations of the $4d$ monomials
$
               u^i v^r, quad 0<=i<d, quad 0<=r<=3 .
$

#pagebreak()

== The interpolation determinant

On $4d$ points in one piece the absolute determinant is zero or at least
$
                 (2B)^(-4d(d-1)) P^(-6d).
$
Clear the $u$ denominators by multiplying each row by $b^(d-1)$, and the $v$ denominators by multiplying each column by $P^r$.

Order the rows by $u$ and take successive divided differences. The original determinant is the new one times the Vandermonde product. For the functions $u^i 2^(r u)$ each divided difference through order $4d-1$ is bounded by $exp(O(d))$, by the derivative formula and Cauchy’s estimate on circles of radius one. Changing to the observed values of $v$ introduces error at most
$
            P^(-A) exp(O(d)) 4d (2B)^(8d)
$
per entry by the explicit divided difference coefficients. This is small since $d log B<=33L$. Consequently the determinant is bounded by
$
                exp(O(d^2)) B^(-(3\/4)(4d)(4d-1)\/2).
$
This is below the lower bound for large $P$, since $6d L<=(6\/32)d^2log B$. The evaluation matrix on the whole piece therefore has deficient rank.

Choose a nonzero relation with maximum absolute coefficient one. Then
$
  f(u)=sum_(r=0)^3 Q_(r)(u)2^(r u), quad deg Q_r<d, quad
  abs(f(u_i))<=P^(-A)exp(O(d))
$
on these first coordinates. Suppose there are at least $d(3d+1)$ of them. Use $d$ disjoint consecutive groups of $3d+1$ each. On each group interpolate the values of $f$ by a polynomial $R$ of degree at most $3d$. By Lagrange interpolation and separation its coefficients are bounded by
$
                         P^(-A)exp(O(d log(B d))).
$
Write $D$ for differentiation. For a fixed $r$, apply the operator
$
                    cal(L)_r=product_(0<=s<=3,s!=r)(D-s log 2)^d
$
to $f-R$. Each linear factor loses at most one zero within the hull of the group by Rolle’s theorem after multiplication by an exponential.

#pagebreak()

Thus at one point in each group interval,
$
      abs(product_(s!=r)(D+(r-s)log 2)^d Q_r)
                    <=P^(-A)exp(O(d log(B d))).
$
Here $s$ ranges from 0 through 3. The bound absorbs the derivatives of $R$ through order $3d$. The $d$ points still have separation at least $(2B)^(-2)$. Interpolate once more to bound the coefficients of this polynomial of degree less than $d$ by the same expression with a larger absolute constant.

Each $(D+alpha)^d$ in this product has inverse given on these polynomials by the expansion of $alpha^(-d)(1+D\/alpha)^(-d)$ through degree $d-1$ in $D$. Its coefficient norm costs at most $exp(O(d log d))$ since $abs(alpha)>=log 2$. Thus all $Q_r$ have coefficients bounded by $P^(-A) exp(O(d log(B d)))$. In the two interpolations the factors from separation are at most $(2B)^(6d)$ and $(2B)^(2d)$. All other losses here are $exp(O(d log d))$. Since $d log B<=33L$ and $log d=o(log B)$, the total loss is at most $P^(264+o(1))$, as in the divided differences. Thus $A=300$ suffices. This contradicts the normalization and proves the estimate on summing over pieces.

== Counting dyadic prime switches

Put $x=log_2 p$ and $w=-log_2(1-1\/p)$. From §2 a switch at $h>=2$ requires
$
                  h x-log_2 x-2w<j<h x-log_2 x-w .
$
The first level is impossible for $P<=J^eta$ and large $J$ with $eta<1$. All relevant $h$ are at most $Q=ceil(4J\/log_2 P)$. With $eta=1\/303$ we have $Q>=P^(A+2)$ for $A=300$. Choose a reduced fraction $a\/b$ with $1<=b<=Q$ and $tau=abs(b x-a)<=1\/Q$ by the pigeonhole principle.

Each prime gives at most
$
                        O(Q\/P+Q\/b)
$
visits. Indeed $h x$ lies within $1\/b$ of $h a\/b$. At most $O(1+b\/P)$ residue classes modulo $b$ can work, each occurring at most $2Q\/b$ times. For $b<P$ one also has $O(1+1\/(P tau))$ visits. Along each possible residue class the phase drifts monotonically in steps of $tau$ across distance at most $Q tau\/b<=1$, visiting an interval of length $O(1\/P)$ modulo one.

#pagebreak()

For $b>=P$ the first visit bound and the prime count give the required $O(1\/L^2)$ after dividing by $J$. For $e^(c sqrt(L))<=b<P$ take successive bands $B<=b<2B$ beginning at this lower endpoint. The point $(a\/b-log_2 P,p\/P)$ satisfies the exponential curve estimate, so the contribution per band is $O(d^2 B^(-1\/4)\/L)$. The sum is $o(1\/L^2)$.

For $b<e^(c sqrt(L))$ there are $O(e^(2c sqrt(L)))$ possible fractions, each determining at most one prime by spacing. The drift bound suffices if $tau>=1\/(Q sqrt(P))$. Otherwise the switch inequality implies
$
              abs(b log_2(a\/b)-k) ≪ P^(-1\/2), quad k=h a-b j,
$
since $h tau<=1\/sqrt(P)$ and $b w=O(b\/P)$. Here $a\/b$ is comparable to $L$ and $k$ to $b log L$. If $a\/b$ is multiplicatively dependent on 2 it is an integral power of 2, with $b=1$. The distance of $log_2 p$ to an integer is at least a constant times $1\/P$, which rules this out.

Otherwise use #link("https://nyjm.albany.edu/j/2020/26-32v.pdf#page=4")[Matveev’s inequality, quoted by Bilu et al., Theorem 3.1] for $b log(a\/b)-k log 2$. The two height parameters can be taken as $C(log b+log L)$ and a constant. The log of the coefficient parameter is $O(log b+log L)$. Thus the log absolute value exceeds $-C'(log b+log L)^2$. Take $c$ small enough that this is above $-L\/3$ for large $L$, a contradiction. This finishes Theorem 8. #qed

== Switches above the prime cutoff

Under the hypothesis of §7 the fraction with no odd switch through $J^eta$ tends to $kappa$. Larger primes may still switch at levels from 2 up to order $J\/log J$. Controlling their total weight in the difference of prime sums is easier than ruling out each individual switch. Only the latter would let us apply Proposition 7 directly.

For example, at $j=28$ the only odd switch is $(p,h)=(65537,2)$. Both prices in §7 stay within one of $rho_(28)$, and
$
 F_2(p,2)<rho_(28)-1<rho_(28)+1<F_1(p,2).
$
Hence $V_0-U=65536$ throughout this interval, although multiplying by $(log x)\/x$ gives less than $0.000169226$.

#pagebreak()

= 16. The difference on the exceptional intervals

#result[Theorem 9.][For the exponent $eta$ of Theorem 8, assume the independence hypothesis of §7 and fix $0<theta<eta\/2$. As $J$ tends to infinity, the proportion of $J<=j<2J$ with
$
             sup_(t_j<=x<t'_j) frac((V_0(x)-U(x))log x,x) <= J^(-theta)
$
tends to $kappa$. The same holds if we choose one point per interval, for instance the integer $ceil(t_j)$.]

In §7 a nonzero difference at an odd prime requires a switch at $rho_j$. The exponents differ by one, say $h-1,h$. The inequalities for $F_1,F_2$ there give
$
      L_p\/p < p^(h-2)(p-1) frac(log x,x) < L_p\/(p-1).
$
At 2 the difference vanishes.

For $J^eta\/2<=P<=J^2$ we bound the average sum of switch weights $L_p\/p$ over $P<=p<2P$ by
$
                          O(P^(-1\/2)+(log P)^2\/J).
$
Choose $Q,a,b$ as in §15 for this range. For $b>=sqrt(P)$ use the first visit bound there and count even all integers in the block. For $b<sqrt(P)$ there are $O(b)$ numerators per denominator, each giving $O(1+P\/(b Q))$ possible integers by the approximation to $log_2 p$. Multiply by $O(Q\/b)$ visits and $O(L\/(P J))$ per visit and sum over $b$. This gives the displayed bound.

Above $J^2$ there are $O(J)$ levels and at most one switch per level, so the total weight is $O((log J)\/J)$ even pointwise. The expected weight above $J^eta$ is therefore $O(J^(-eta\/2)+(log J)^3\/J)$. Markov’s inequality and Theorem 8 give the lower limit $kappa$.

For the upper limit keep any fixed finite set of odd primes. In the interior of a switch interval, away from its endpoints, that prime contributes at least a fixed positive amount for large $j$ by §7. Both log prices move by $O(1\/t_j)$ from $log rho_j$ across the window. Use finite equidistribution, shrink the endpoint neighborhoods to zero and exhaust the primes. #qed

#pagebreak()

= 17. A lower bound from pairs of primes

#result[Proposition 10.][Without the independence theorem for prime logarithms, the lower limiting proportion in Theorem 9 is at least $1\/25$. The same lower bound holds for the absence of odd switches through $J^eta$ in Theorem 8.]

We retain the classical estimate of Matveev in §15. For an odd prime put $alpha_p=L_2\/L_p$. This is irrational by unique factorization. Each individual switch therefore has limiting probability $q_p$. For $5<=p<=31$ an interval computation excludes
$
 a alpha_3+b alpha_p in ZZ, quad 0<abs(a)<100, quad 0<b<400 .
$

The group of relations of the two frequencies has rank at most one, since two independent relations would force both numbers to be rational. If there is no relation the phases are independent in the limit by geometric summation. Otherwise let $(a,b)$ generate the relation group with $b>0$.

Take $u$ uniform on the unit circle and $v$ uniform among the $b$ solutions of $b v=-a u mod 1$. Each Fourier coefficient is one on multiples of $(a,b)$ and zero elsewhere. These are the limiting coefficients of $(j alpha_3,j alpha_p)$ by geometric summation. This argument includes disconnected subgroups. We may interchange the two coordinates. Initial translations rotate the testing arcs, whose boundaries are null.

If $b>=400$, among the $b$ equally spaced points the fraction in the second arc is at least $q_p-1\/400$. Otherwise $abs(a)>=100$ and we condition on the second coordinate. In either case the intersection probability is at least
$
                 m_p=min(q_3(q_p-1\/400), q_(p)(q_3-1\/100)).
$
At 110 and 180 bits Arb verifies the exclusions above and the bounds
$
    sum_(2<p<=2^20) q_p+29\/195<1.0833, quad
    sum_(5<=p<=31)m_p>0.1251 .
$

By Lemma 2 the first bound includes the full remaining tail of widths. Count the event at 3 and the other events outside it. At any fixed cutoff above 31 the uncovered fraction has lower limit at least $1-1.0833+0.1251>1\/25$. Sum the first bound of Theorem 8 above that fixed cutoff through $J^eta$, then let the fixed cutoff grow. The tail estimate in §16 gives the assertion for Theorem 9. #qed

#pagebreak()

= 18. Exchanges with first powers

At $rho=rho_j$, $j>=4$, suppose the only switch is at $(p,2)$. Give both optimizing odd parts exponent $j+1$ at 2. For cost $i$ the integer with the other odd part has objective loss $D=abs(C-rho log p)$, with $C=p^(1-i)(p-1)^(1+i)$. Let $x$ be the large solution of $x-i=rho log x$ and $B=x-i$.

#result[Proposition 11.][That integer is also optimal at its own cost in row $i$ under the following assumptions.
- $D<2^(j-1)$, and $abs(v-i-rho log v)<=D$ with $v>=3$ implies $v>2rho$.
- At every other odd increment of level $h>=2$ the absolute difference between charge and $rho log q$ at its prime $q$ exceeds $D$.
- $3D<C$ and $C+2^j+3D<B$.]

A larger integer costing no more would have smaller loss and leave less than $D$ unused. It must correct the square, since the candidate maximizes the objective in every other increment. It cannot change a different higher odd increment. At 2 it can move only to the other tied exponent. For permutation cost this is a removal, for matrix cost an addition. It goes in the same direction as the square correction. Together they cost $C$ or $C+2^j$ in absolute value.

Every altered first power contributes an objective penalty, and these penalties sum to less than $D$. Its charge differs from $B$ by at most twice its penalty by the mean value theorem since $1-rho\/v>1\/2$ up to the root from either side in this band. The signed total for first powers therefore lies within $2D$ of an integer multiple of $B$. Allowing for unused cost places $C$ or $C+2^j$ within $3D$ of such a multiple, a contradiction. #qed

Both rows pass the test at $j=6,28,37,210$. The primes are $17,65537,1686109$ and $422302908392619347846745983425573$. The calculation brackets the possible increments at each level by convexity of charge minus $rho log v$ and uses interval arithmetic for strict inequalities. For $j=6$ direct optimization gives
$
     g(28736)=G(28488), quad g(29008)=G(28744)=17g(28736).
$
The four pairs raise the total to 350 distinct values. Whether $g$ and $G$ share infinitely many values remains open.

#pagebreak()

= 19. Formal verification and doubling probability

== Lean statement of Theorem 1

The files `OrderQuestions.lean` and `DoublingQuestion.lean` define the groups, the two costs and the rule for ties using only Mathlib. In `AnswerDouble.lean` the theorem `Nicolas.answer_doubling` proves that both group maxima are attained, that the set of log prices in Theorem 1 is measurable and has the stated length bound, and that $G$ and $2g$ have infinitely many common values.

The proof uses the elementary covering argument of §§2–4. Lean 4.37.1, Con-Ron, Con-Leche and Nanoda checked the exported proof. It uses neither a prime number theorem nor algebraic independence of logarithms.

Theorem 3 and the exact proportions in §§15–16 use the #link(OAI)[OpenAI prime-logarithm theorem]. We checked the Lean 4.34.1 exports for _ComplexLogarithms_ in #link(sut)[A. Sutherland’s verification records]. The finite torus argument in Lean 4.37.1 takes that statement as a hypothesis. We compared the two statements by inspection. Theorem 1 has no such dependency.

== The probability of doubling

To compute $kappa$ in §5 write $w_p=(p-1)\/p^2$. For $p>P>=10^4$,
$
          abs(log(1-q_p)+w_p\/L_p)<=5\/(p^2 L_p).
$
Indeed $0<r_p-w_p<=2\/p^2$ and $abs(log(1-q_p)+q_p)<=q_p^2$. Summing the bound costs at most $5\/(P log P)$. It remains to compute
$
 W=sum_p frac(w_p,L_p)=integral_1^2 sum_p p^(-s) dif s
  =sum_(j>=1)frac(mu(j),j) integral_1^2 log zeta(j s) dif s .
$
The last equality follows by Möbius inversion of the Euler product. For $j>=2$ the integrand lies between 0 and $3 dot 2^(-j)$ by the integral test. For $j=1$ integrate $log((s-1) zeta(s))$ and add one. The omitted terms after $j=135$ contribute at most $3 dot 2^(-135)$.

Thus $log kappa$ equals $-W+1\/(4 log 2)$ plus the sum of $log(1-q_p)+w_p\/L_p$ for odd primes. Interval arithmetic through $P=200 thin 000$ gives $abs(kappa-0.32819)<2.18 dot 10^(-6)$.

#pagebreak()

= 20. Computational checks and references

The accompanying files include the Lean sources, the verification commands and the numerical tests. The #link(N+"#page=8")[example at 700] in §13 uses the incremental costs directly. The two root searches at the dyadic prices use different variables and integer brackets. They check the endpoints by interval arithmetic. Where a positive witness is needed, primality is tested with FLINT.

For each common order, `common-orders.csv` specifies $j$, the valuation $j+1$ at 2 and the choice of odd part. When the odd parts differ, the last columns identify the prime and the exponent at the switch. Thus the order is specified even when its decimal expansion is impractical. The script `common_orders.py` recomputes all 350 rows and checks the exchange inequalities at the four square switches.

From the paper directory, install the packages in `experiments/requirements.txt` in a Python environment and run the commands below. The tests use assertions, so Python optimization must be off.

#text(size: 10.5pt)[```sh
python3 -I -B -W error experiments/superchampions.py --last 15 --survey 1024
python3 -I -B -W error experiments/dyadic_prices.py --end 1024
python3 -I -B -W error experiments/dyadic_overlaps.py
python3 -I -B -W error experiments/square_exchanges.py
python3 -I -B -W error experiments/order_divisibility.py --limit 200000
python3 -I -B -W error experiments/nicolas_gaps.py
python3 -I -B -W error experiments/common_orders.py \
    --check experiments/common-orders.csv
```]

== References

#link(N)[J.-L. Nicolas, _Comparaison des ordres maximaux dans les groupes_ $GL(n,ZZ)$ _et_ $S_n$], Acta Arithmetica 96 (2000), 175–203, Proposition 2 and Lemma 10.

#link(GM)[L. Guth and J. Maynard, _New large value estimates for Dirichlet polynomials_], arXiv:2405.20552v2, Corollary 1.3.

OpenAI, #link(OAI)[_NumericalPeriods.lean_], algebraic independence of prime logarithms. See #link(sut)[A. V. Sutherland’s verification records for _ComplexLogarithms_].

D. Campagnoli, _Maximal orders of integral matrices and permutations_, working paper, §§5–10. The precision in §7 is used in (9).

#note[Working paper. Daniel Campagnoli directed the project. AI agents developed the arguments and wrote the paper and code. Results 3–11 have written proofs. The computations for Propositions 10–11 use interval certificates.]
