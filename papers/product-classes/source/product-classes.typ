#import "layout.typ": *
#set document(title: "Products of numbers with prescribed irrationality exponents",
  author: "Daniel Campagnoli")
#show: layout
#set text(size: 12.3pt)
#set par(leading: .72em, spacing: .98em)
#let dimH = $op("dim")_"H"$
#let Ed = "https://people.math.osu.edu/edgar.2/preprints/gauge_variation/gauge.pdf"
#let dimP = $op("dim")_"P"$
#let HH = $cal(H)$
#let RR = $bb(R)$
#let QQ = $bb(Q)$
#let S = "https://arxiv.org/pdf/2002.08228v5"
#let M = "https://arxiv.org/pdf/2611.07177v1"
#let E = "https://www.renyi.hu/~p_erdos/1962-18.pdf"
#let G = "https://arxiv.org/pdf/2507.03554"
#let D = "https://arxiv.org/pdf/1504.04984v1"
#let KTW = "https://arxiv.org/pdf/1312.7154v1"
#let Mo = "https://arxiv.org/pdf/2603.25071v1"
#let P = "https://doi.org/10.1016/0019-3577(92)90010-I"
#paper-title([Products of numbers with prescribed \ irrationality exponents], author: [Daniel Campagnoli  #h(6pt)#text(size: 9pt)[#link("https://github.com/campers/ai-maths")[AI-generated mathematics, manuscript and Lean proofs]]])

#tag[Abstract.]Let $W_r$ be the set of real irrationals of irrationality exponent $r$. We characterise the products $W_r W_s$ by uniform rational approximation to the proposed product. For $2<=r<=s$ with $r$ finite, every irrational of exponent at most $r$ occurs. The complement has zero Hausdorff measure in dimension $2\/r$. Its dimension tends to $2\/r$ as finite $s$ tends to infinity. This answers Problem 5 of Schleischitz. For each product, either factor ranges over a set of local Hausdorff dimension $2\/s$ and packing dimension one.

= 1. Products and exceptional sets

For irrational $x$, let $mu(x)$ be the supremum of the real $u$ such that $abs(x-p\/q)<q^(-u)$ for arbitrarily large positive integers $q$ and suitable integers $p$. We write $W_r={x in RR without QQ : mu(x)=r}$. Thus $W_infinity$ consists of the Liouville numbers. Put $A B={a b:a in A,b in B}$.

Schleischitz #link(S+"#page=11")[\[9, Problem 5\]] asks for an analogue of his Theorem 3.4 for these products. For sums he obtains inclusion of $W_2$ and a dimension bound $2(2m-1)\/(m^2-m)$ for the complement when the smaller exponent $m$ exceeds $(5+sqrt(17))\/2$.

#result([Theorem 1.])[For every finite $m>=2$ and $r,s in [m,infinity]$,
$
 union.big_(2<=u<=m) W_u subset.eq W_r W_s, quad
 HH^(2/m) (RR without W_r W_s)=0.
$
Moreover
$
 lim_(s->infinity) dimH (RR without W_m W_s) = 2/m,
$
where the limit uses finite $s$.]

In particular every product has full Lebesgue measure. The dimension of the complement tends uniformly to zero as the smaller exponent tends to infinity. Zero itself cannot occur. In §9 we deduce
$
                 W_r W_s = (W_r+W_s) without {0}.
$
For example $W_2 W_6$ consists of all irrationals. Increasing the second exponent to seven excludes a set of irrationals of dimension $1\/6$.

#pagebreak()
= 2. Uniform approximation criterion for excluded products

Write $A_r$ and $B_s$ for the irrationals of exponent at most $r$ and at least $s$, respectively. Suppose $2<=r<=s<=infinity$ and $r$ is finite. Let $E(r,s)$ consist of the reals $z$ for which there are fixed real $t>r$ and $K>0$, with $t(1+K)<s$, such that for every sufficiently large real $P$ there exist integers $u,d$ satisfying
$
  1<=d<=P^K, quad abs(z-u/d)<=(P d)^(-t). quad (1)
$
At $s=infinity$ the condition $t(1+K)<s$ is automatic. Reduction of a fraction preserves both inequalities.

#result([Theorem 2.])[For $r,s$ as above,
$
  W_r W_s = A_r B_s = RR without (E(r,s) union {0}).
$
Also $W_infinity W_infinity=RR without {0}$.]

#tag[Proof of necessity.]Reciprocation preserves the irrationality exponent. Indeed, if $m\/p$ approaches an irrational $x$ with error less than $p^(-v)$ for some $v>0$, then $abs(m) asymp_x p$ eventually and $p\/m$ approaches $1\/x$ with error $O_(x)(p^(-v))$. Take every smaller order and apply the same argument to the reciprocal.

It therefore suffices to test the relation
$
                        y=z x, quad x in B_s, quad y in A_r.
$
If (1) holds, take arbitrarily large $p$ with $abs(x-m\/p)<p^(-t(1+K))$. Apply (1) at $P=p$. Then $p d<=p^(1+K)$ and
$
 abs(z x-(u m)/(d p))
 <= abs(x) abs(z-u/d)+abs(u/d) abs(x-m/p)
 <<_(x,z) (p d)^(-t).
$
Thus $z x$ is rational or has exponent at least $t>r$. Both exclude $z x in A_r$.

For two infinite orders, $W_infinity$ and its inverse image under $x mapsto z x$ are dense $G_delta$ sets when $z!=0$. Their intersection gives the required factors $z x$ and $1\/x$. This is the product theorem of Erdős #link(E)[\[3\]].

For the converse at finite $r$ fix $z!=0$ outside $E(r,s)$. We construct $x in W_s$ with $z x in W_r$. For a rational centre $m\/p$ close to $x$, a good approximation $a\/b$ to $y$ gives a rational slope $p a\/(m b)$ close to $z$. Its reduced denominator can be much smaller than $abs(m b)$. We count all pairs giving such slopes, including the repetitions.

#pagebreak()
= 3. Counting rational slopes

Confine $x$ to a fixed compact interval of positive length avoiding zero and put $y=z x$. Choose one coordinate as the source. In that coordinate let $J$ be the current interval of length $lambda>0$. A tested coordinate is $beta$ times the source, with $beta$ equal to $1,z$ or $1\/z$. Constants may depend on the initial interval and $z$. At scale $P$ consider all integer pairs
$
      P<p<=2P, quad m/p " in the middle half of " J. quad (2)
$
There are at least $lambda P^2\/8$ pairs for large $P$. Throughout this section repeated fractions count with multiplicity.

#result([Lemma 3.])[Fix $F>2$ and $0<eta<k$. The pairs in (2) for which
$
 abs(beta m/p-a/b)<=2b^(-F), quad P^eta<=b<=P^k quad (3)
$
for some integers $a,b$ number $o(P^2)$ in the following cases.
+ If $k<1$, the estimate holds for all sufficiently large $P$.
+ If $k>=1$, $beta=z$, $z in.not E(r,s)$, $F>r$ and $F k<=s$, it holds along an unbounded set of scales independent of $J$.]

#tag[Proof.]For $k>=1$, choose $r<t<F$ and $delta>0$ with $t(k+delta)<s$ and $delta t<eta(F-t)$. Set $K=k-1+delta$. Use scales at which (1) fails. For $k<1$ take $0<delta<=1-k$.

In each dyadic block $B<=b<2B$ of (3), starting at $P^eta$, put $u=p a$, $v=m b$, $X=C P B$, $H=C B^(-F)$. For $C$ large we have $0<abs(u),abs(v)<=X$ and $abs(beta-u\/v)<=H$, since both coordinates stay away from zero. Pick the reduced fraction $c\/d$ of any hit in a nonempty block. Then $d>=B P^(delta-1)$. This is automatic for $k<1$. Otherwise a smaller $d$ gives $d<=P^K$ and $(P d)^t H<=C P^(delta t-eta(F-t))<1$, contradicting failure of (1).

The integer $u d-v c$ has modulus at most $2X d H$. It fixes $v$ modulo $d$, and $v$ then fixes $u$. Since $d<=X$, the number of pairs $(u,v)$ is at most
$
 (1+4X d H)(1+2X/d) <= 3X/d+12X^2 H << P^(2-delta)+P^2 B^(2-F).
$
Each pair has at most $tau(abs(u)) tau(abs(v))$ preimages, since $p$ divides $u$ and $b$ divides $v$. For any $epsilon>0$, $tau(n)<<_epsilon n^epsilon$. Indeed $j+1<=2^j<=p^(epsilon j)$ for primes $p>=2^(1\/epsilon)$, and at each smaller prime $(j+1)\/p^(epsilon j)$ is bounded. Since $X << P^(1+k)$, this costs $P^(o(1))$. Before this loss the saving is a power of $P$ with exponent $min(delta,eta(F-2))>0$. Summing over $O(log P)$ blocks proves the lemma. #qed

#pagebreak()
= 4. Construction of the two factors

#tag[Proof of Theorem 2, continued.]At pair $n=1,2,...$ first force an approximation to $x$ and then one to $y$. Put $w_y=r$ and $w_x=s$, using $w_x=r+n$ when $s=infinity$. In this pair use the powers
$
      R_i=w_i+1/n, quad F_i=w_i+1/(n+2) quad (i=x,y).
$
At either step let $nu$ be the source power $w_i$ and put $k_i=nu\/F_i$ for each test coordinate. Fix $0<c_0<=min(1,abs(z),1\/abs(z))\/16$. The proposed child in the source coordinate is the closed interval of radius $c_0 P^(-nu)$ about a centre (2). It lies in the parent for large $P$. In each coordinate the variation from the centre is at most $P^(-nu)$.

For each $i$, require throughout this child
$
     abs(i-a/b)>b^(-R_i) quad (L_i<=b<=P^(k_i), a in bb(Z)). quad (4)
$
Here $L_i>=1$ is inherited from the previous step. Failure forces a centre hit with error at most $b^(-R_i)+P^(-nu)<=2b^(-F_i)$. Choose $eta>0$ with $eta<k_i$ and $eta R_i<=1$ for both coordinates. For $b>=P^eta$ apply Lemma 3. Only forcing $x$ and testing $y$ can give $k_i>=1$. Then $beta=z$, $F_y>r$ and $F_y k_y=nu<=s$. Thus we need at most one restricted set of scales per step.

For $L_i<=b<P^eta$ the centre error is at most $2b^(-R_i)$. On a dyadic block $B<=b<2B$ starting at $L_i$, the distinct rationals are spaced by at least $1\/(4B^2)$ in a segment of length at most $abs(beta) lambda+4B^(-R_i)$. There are $O_(z)(1+lambda B^2)$ of them. For each fixed $p$, each removes at most
$
  1+4p B^(-R_i)/abs(beta) <<_z P B^(-R_i)
$
numerators, since $B^(R_i)<=P$. Summing over $p$ and doubling $B$ gives the bound
$
          C(z,R_i) P^2 (L_i^(-R_i)+lambda L_i^(2-R_i)). quad (5)
$
Take each (5) below $lambda P^2\/80$, initially by increasing $L_i$. To preserve this, set $L'_i=P^(k_i)$ at the next step. The next parent has length $asymp_z P^(-nu)$ in either coordinate, since their lengths differ by the fixed factor $abs(z)$. The next power $R'_i$ exceeds $F_i$, even across a change of pair. The two relative costs at the next step are therefore bounded by a constant times
$
             P^(nu-k_i R'_i)+P^(k_(i)(2-R'_i)) -> 0.
$
The next powers and their constants are fixed before choosing $P$.

#pagebreak()
= 5. Separation and local multiplicity

Choose $P$ sufficiently large among the allowed scales, so both cutoffs increase by at least one and the remaining errors from Lemma 3 total less than $lambda P^2\/40$. At least $lambda P^2\/16$ pairs survive. Iterate with scales tending to infinity. The nested compact intervals in $x$ have a common point.

For each coordinate the ranges in (4) cover all sufficiently large denominators. They exclude rational values by testing multiples of a putative denominator. At finite orders they also give $mu(i)<=w_i$ since $R_i->w_i$. Both coordinates are forced infinitely often with denominator $p<=2P$ and error at most $P^(-nu)$, giving every order below the required one. The same argument gives infinite order if $w_x=r+n$. Hence $x in W_s$ and $y=z x in W_r$, and $z=y(1\/x)$. This finishes Theorem 2. #qed

#result([Lemma 4.])[At each step at least $c lambda P^2$ distinct surviving centres have reduced denominators in $[epsilon P,2P]$, with absolute $c,epsilon>0$. Distinct centres have distance at least $1\/(4P^2)$. At a step forcing $x$ we may also discard all children meeting one prescribed closed null set, with a fixed reduction of $c$.]

#tag[Proof.]For each reduced denominator $q<epsilon P$ there are at most $1+lambda q$ reduced fractions in the source interval. Each occurs at most $2P\/q$ times. The sum of these multiplicities is
$
  O(P log P + epsilon lambda P^2).
$
Choose $epsilon$ small and then $P$ large for the given parent. At least half of the surviving pairs remain. Each remaining fraction occurs at most $2\/epsilon$ times. The distance bound follows by cross multiplication.

Let $K$ be closed and null. A discarded centre is within $1\/(16P^2)$ of $K inter J$. The open intervals of this radius about the discarded centres are disjoint. Their union has length tending to zero because $K inter J$ is compact and null. Hence only $o(P^2)$ centres are lost. #qed

To obtain continuum many choices, retain two children at each step. They are disjoint by Lemma 4. The argument works in any prescribed open interval of $x$ avoiding zero. All finitely many parents at a common depth use the same powers and the same possible restriction on $P$. One scale suffices for that depth.

#pagebreak()
= 6. Hausdorff and packing dimensions of the factor sets

#result([Theorem 5.])[For $2<=r<=s<=infinity$ and $z in W_r W_s$, let $F$ denote either set of possible individual factors. In every bounded open interval $I$ of positive length,
$
    dimH (F inter I)=2/s, quad dimP (F inter I)=1,
$
where $2\/infinity=0$. At $s=2$ the set is conull in $I$. If $s>2$, removing any countable union of closed null sets from $F inter I$ leaves a set of non-$sigma$-finite $HH^(2/s)$ measure.]

#tag[Proof.]For the factor in $W_r$ take $u=z x$ as in §4. For the factor in $W_s$ perform the construction with target $1\/z$ and take $u=x$, since $z\/x=1\/(x\/z)$. The reciprocal target occurs by inversion. In each case restrict $x$ to a suitable initial interval avoiding zero and pull closed null sets back by the indicated linear map.

At $s=2$ the possible factors form $W_2 inter z W_2$, conull by Dirichlet’s theorem and the rational covers in §7. For $r=s=infinity$, the category argument in §2 survives removal of countably many closed null sets. The remainder is uncountable. The dimension upper bound in all cases follows from the same rational covers for $W_s$, since the other factor belongs to $z W_s$.

Assume $r$ finite and $s>2$. Put $d=2\/s$. Reduce each forcing power to $nu=max(2,w_i-1\/(2n))$, using this new $nu$ in $k_i$. All upper tests remain valid, since $k_i R'_i>nu$. The forced orders have the same limits. We now have $nu d<2$ at every step. At the $j$th step forcing $x$ avoid the $j$th closed null set by Lemma 4.

In the $x$ coordinate a parent of length $l$ has at least $N >>_z l P^2$ children of length $l' asymp_z P^(-nu)$ with gaps $>>_z P^(-2)$. Take $P$ so large that $l'<l\/2$ and $N(l')^d>=2l^d$. Split mass equally at each parent. A level-$j$ child has mass at most $2^(-j)(l_j\/l_0)^d$, with lengths common to each level.

An interval of length $l_j<=h<l_(j-1)$ meets at most two parents. For $h<=P^(-2)$ it meets boundedly many children. Otherwise the fraction of children met in either parent is $O_(z)(h\/l_(j-1))$. Since $d<=1$, the two estimates give
$
               "mass" <<_z 2^(-j)(h/l_0)^d = o(h^d).
$
Thus any set of finite $HH^d$ measure has probability outer measure zero, by covering it at arbitrarily small diameters.

#pagebreak()
#set par(leading: .66em, spacing: .9em)
= 7. Sharpness of the uniform dimension bound

#tag[Conclusion of Theorem 5.]Every countable cover of $F inter I$ contains a set $U$ whose closure has length greater than some $c>0$, by deletion or conullity. Choose centres in $U$ more than $h$ apart. While $2n h<c$, the $n$ closed intervals of radius $h$ cannot cover $U$, since they would cover its closure. We obtain at least $c\/(2h)$ disjoint open intervals of diameter $h$ centred in $U$.

For $0<d<1$ summing $h^d$ over these intervals gives at least $(c\/2)h^(d-1)->infinity$. Thus $U$ has infinite packing premeasure and $F inter I$ has infinite packing measure by #link(Ed+"#page=2")[\[10, §1A\]]. For $d>1$ and any packing centred in $I$ with diameters $h_i<=h$, their sum is at most $abs(I)+2h$ by disjointness. Thus $sum_i h_i^d<=(abs(I)+2h)h^(d-1)->0$, giving $dimP (F inter I)=1$. #qed

#tag[Rational covers.]In a bounded interval there are $O(q)$ rational centres of denominator $q$. For $v>m$ the balls of radius $q^(-v)$ cost $sum_(q>=N) O(q^(1-2v\/m))->0$ in dimension $2\/m$. Take a countable union over rational $v>m$ and bounded intervals. The irrationals of exponent greater than $m$ thus have zero $HH^(2/m)$ measure. Varying $m$ gives the bounds in §6.

#tag[Proof of Theorem 1.]An irrational target missed by $W_r W_s$ for $r,s>=m$ admits (1) with $t>m$. Indeed the two-infinite case misses no irrational. The denominators in (1) tend to infinity by irrationality, so the target has exponent at least $t$. The inclusion and nullity follow by the preceding cover, adding the rationals for the measure claim.

To prove optimality fix $0<d<2\/m$. Choose $w>m$ with $w d<2$, then $L>w$ with $L(2-w d)>w(1-d)$. Set $P_(j+1)=P_j^L$ with $P_1$ large. Starting in $[1,2]$, keep the distinct centres (2) of reduced denominator at least $epsilon P_j$, with child radius $P_j^(-w)\/16$. Here there are no tests (3) or (4). The argument of Lemma 4 gives $N >> l P_j^2$ children at every parent. The error $O(P_j log P_j)$ is negligible since $l asymp P_(j-1)^(-w)$ and $L>w$.

The choice of $L$ ensures $N(l')^d>=2l^d$ uniformly, since the ratio is bounded below by a constant times $P_(j-1)^(L(2-w d)-w(1-d))$ after the first step. The interval estimate of §6 gives dimension at least $d$.

Fix $m<t<w$ and $K>L t\/(w-t)$. For each large $P$ take the last $j$ with $2P_j<=P^K$. At that level let $u\/b$ be the centre above a point $z$ of the compact set. Then $b<=P^K$ and
$
 (P b)^t <= (2P_(j+1))^(t/K) (2P_j)^t <= 2^(t+t/K) P_j^(t+L t/K) < P_j^w
$
for all sufficiently large $P$. Since $abs(z-u\/b)<=P_j^(-w)\/16$, condition (1) holds. The same compact set is missed by $W_m W_s$ for every $s>t(1+K)$. It contains no rational $a\/c$. For large $j$ the centre has reduced denominator greater than $c$, so $abs(a\/c-u\/b)>=1\/(2c P_j)$. Using any $d'$ in $(d,2\/m)$ in the construction yields dimension strictly greater than $d$. Let $d$ tend to $2\/m$. #qed

#pagebreak()
#set par(leading: .72em, spacing: .98em)
= 8. Maximum exponent of the second factor

For irrational $z$ and finite $r>=2$, write $m_(z)(r)$ for the supremum of zero and all $d>0$ for which every sufficiently large real $X$ admits a reduced fraction with
$
               1<=q<X, quad abs(z-p/q)<=1/(X^d q^r). quad (6)
$

We have $m_(z)(r)<=1$. If $d>0$ works in (6), it gives unbounded reduced approximants $u\/Q$ within $1\/(2Q^2)$ of $z$, since $z$ is irrational. Compare each with its witness $p\/q$ at $X=Q$. They are distinct, so
$
      1/(q Q) <= 1/(2Q^2)+1/(Q^d q^r), quad q^(r-1)<=2Q^(1-d).
$
As $q->infinity$, this forces $d<1$.

#result([Theorem 6.])[For every finite $s>=r$ and irrational $z$,
$
 z in W_r W_s quad arrow.l.r.double quad (s-r) m_(z)(r)<=r^2.
$
The product $W_r W_infinity$ contains $z$ precisely when $m_(z)(r)=0$.]

#tag[Proof.]Suppose (1) holds. Set $P=(X\/2)^(1/K)$ and reduce the fraction. This gives (6) at every $0<d<t\/K$. For finite $s$ we have $(s-r)t\/K>r^2$. Conversely, if $(s-r)m_(z)(r)>r^2$, choose an available $d$ with $(s-r)d>r^2$ and then choose
$
           r/d < K < (s-r)/r.
$
Take $t>r$ so close to $r$ that $t(1+K)<s$ and $t(1+K)<K(d+r)$. At $X=P^K$ the witness of (6) satisfies
$
                P^t q^(t-r) <= P^(t+K(t-r)) <= X^d .
$
This is (1). For $s=infinity$ simply drop the upper restriction on $K$. #qed

Thus the last admissible partner of $r$ is $r+r^2\/m_(z)(r)$ when $m_(z)(r)>0$. Equality is always included, even if the supremum in (6) is not attained. At $r=2$ this exponent $m_(z)(2)$ is German’s weak uniform exponent #link(G+"#page=2")[\[4, Definition 2\]] minus one. Applying his test at $X\/2$ absorbs the endpoint difference at every smaller positive order.

#tag[Finite target order.]If $mu(z)=w<infinity$, the separation argument also gives
$
               m_(z)(r)<=max(0,(w-r)/(w-1)).
$
Indeed take any $V>max(w,r)$. The witness at $Q$ has error greater than $q^(-V)$ eventually, so $q>=Q^(d\/(V-r))$. Combine this with $q^(r-1)<=2Q^(1-d)$, let $Q$ tend to infinity and then decrease $V$ to $max(w,r)$. For example $W_2 W_7$ contains every irrational of exponent at most six, including the endpoint.

#pagebreak()
= 9. Equality of product and sum sets away from zero

The dimension formula uses #link("https://github.com/campers/ai-maths/tree/main/papers/sumset-counterexample")[the companion sumset paper], Theorems 1 and 4.

The proof of Theorem 1 used only products. The addition theorem gives a further identity and an exact formula for each pair.

#result([Corollary 7.])[For all $r,s in [2,infinity]$,
$
          W_r W_s=(W_r+W_s) without {0}.
$
If $r=s$ the product is the punctured line. If $r<s<=r(r+1)$ the product consists of all irrationals.]

#tag[Proof.]For $r<=s$ with $r$ finite, Theorem 4 of the companion paper \[1\] identifies the complement of $W_r+W_s$ by precisely (1). Apply Theorem 2 here. At two infinite orders the sum is the line by the same category argument as for products. For equal finite orders condition (1) cannot hold. When $r<s$ every rational satisfies (1), and Theorem 6 with $m_(z)(r)<=1$ gives the assertion up to $r(r+1)$. #qed

For $r(r+1)<s<infinity$, put $a=(s-r)\/r^2$. Corollary 7 and \[1, Theorem 1\] give
$
 dimH (RR without W_r W_s) = cases(
    display((s-r(r+1))/(r(s-2r))) &"if " s<=2r^2,
    display(((a sqrt(2r)-sqrt(a(r-2)+1))/(a r+1))^2) &"if " s>2r^2.
  )
$
The dimension is $2\/r$ when $r$ is finite and $s=infinity$. In all these cases the Hausdorff measure at the stated dimension is zero. For instance, the complement at $(2,7)$ has dimension $1\/6$. At $(2,30)$ it has dimension $169\/225$.

#tag[Common targets.]For each finite $m>=2$,
$
 inter.big_(r,s in [m,infinity]) W_r W_s
 = inter.big_(n>=1) W_m W_(m+n)
 = W_m W_infinity.
$
Indeed any obstruction for orders at least $m$ is one at $(m,infinity)$. Conversely any witness $t,K$ there works once $m+n>t(1+K)$. All these products exclude zero. Even restricting the first intersection to finite exponents gives the same set.

#tag[Three factors.]If $r$ is the least of three prescribed orders and is finite, the product of the other two classes contains $W_r$ by Theorem 1. Multiplication by $W_r$ therefore gives every nonzero real. If all three orders are infinite use §2 twice.

#pagebreak()
#set par(leading: .66em, spacing: .9em)
= 10. Prior results and verification

Erdős #link(E)[\[3\]] proved the two-Liouville case. Kumar, Thangadurai and Waldschmidt #link(KTW+"#page=4")[\[5, Corollaries 2 and 3\]] imply local uncountability there. At equal finite orders above two, the deletion assertion of Theorem 5 also follows from Durand #link(D+"#page=37")[\[2, Proposition 6.2, Theorem 6.2\]] and #link(D+"#page=64")[§10]. For $s>2$ use the gauge $h^(2/s)\/log(1\/h)$ for small $h$ and approximation function $q^(-s)$. The defining series diverges. The complement of the deletions is a conull $G_delta$ set and belongs to every large intersection class. Intersecting with it and a nonzero rescaling of the approximation set gives infinite measure for $h^(2/s)\/sqrt(log(1\/h))$. Higher orders in either coordinate form a countable union of sets of smaller dimension.

Petruska #link(P)[\[8, Theorem 1\]] gives strong Liouville targets missed at every $(r,infinity)$ with $r$ finite. Marques #link(M+"#page=3")[\[6, Definition 1.1\]] uses the inequality in (1) for large integer scales at every integer order, allowing the denominator power to depend on the order. His coefficient field describes the targets missed for every such $r$ by #link(M+"#page=4")[\[6, Theorems 1.2 and 1.3\]], applied to $X mapsto z X$ for $z!=0$. Zero is immediate. Theorem 2 treats each prescribed pair individually. At $r=2$, Moshchevitin #link(Mo+"#page=4")[\[7, Theorem 1\]] gives $m_(z)(2)<=(w-2)\/(w-1)$ for $mu(z)=w<infinity$.

#tag[Formal verification.]Lean 4 proves Theorems 1, 2, 5 and 6 and Corollary 7. The proof of packing dimension uses disjoint intervals as in §7. Lean checks sharpness twice, once using \[1\] and once by constructing a compact set missed at every sufficiently large partner order.

#block[
#set text(size: 10.3pt)
#set par(leading: .48em, spacing: .57em, justify: false)
#tag[References]

#set par(hanging-indent: 1.42em)
\[1\] D. Campagnoli. _Sums of numbers with prescribed irrationality exponents._ Companion manuscript, version 3, 28 December 2026, Theorems 1 and 4.

\[2\] A. Durand. #link(D)[_Describability via ubiquity and eutaxy in Diophantine approximation._] arXiv:1504.04984v1 (2015).

\[3\] P. Erdős. #link(E)[_Representations of real numbers as sums and products of Liouville numbers._] Michigan Math. J. 9 (1962), 59–60.

\[4\] O. N. German. #link(G)[_On the weak uniform Diophantine exponent of a real number._] arXiv:2507.03554v1 (2025).

\[5\] K. Senthil Kumar, R. Thangadurai and M. Waldschmidt. #link(KTW)[_Liouville numbers and Schanuel’s conjecture._] arXiv:1312.7154v1 (2013).

\[6\] D. Marques. #link(M)[_Mahler’s problem on Liouville numbers II. Rational maps._] arXiv:2611.07177v1 (2026).

\[7\] N. Moshchevitin. #link(Mo)[_Weak approximations, Diophantine exponents and two-dimensional lattices._] arXiv:2603.25071v1 (2026).

\[8\] G. Petruska. #link(P)[_On strong Liouville numbers (a problem of P. Erdős)._] Indag. Math. (N.S.) 3 (1992), 211–218.

\[9\] J. Schleischitz. #link(S)[_Metric results on sumsets and Cartesian products of classes of Diophantine sets._] #link("https://doi.org/10.1007/s00025-023-02000-7")[Results Math. 78 (2023), article 215.] Numbering follows arXiv:2002.08228v5.

\[10\] G. A. Edgar. #link(Ed)[_Packing measure as a gauge variation._] April 1993 revision, §1A, (1.1)–(1.2).
]
#note[Daniel Campagnoli directed the project. AI agents developed the mathematics and wrote the paper and Lean proofs.]
