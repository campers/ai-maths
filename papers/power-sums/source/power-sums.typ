#import "layout.typ": *
#set document(title: "Components and regular sequences of power sums", author: "Daniel Campagnoli", date: none)
#show: layout
#set text(size: 12.1pt)
#set par(leading: .66em, spacing: .91em)
#let CC = $bb(C)$
#let PP = $bb(P)$
#let NN = $bb(N)$
#let dim = math.op("dim")
#let ht = math.op("ht")
#let gcd = math.op("gcd")
#let ann = math.op("ann")
#let css = "https://www.math.utah.edu/~singh/publications/conca_singh_soundararajan.pdf"
#let ku = "https://arxiv.org/pdf/1309.1098v2"
#let dz = "https://doi.org/10.1016/j.aim.2009.06.021"
#let km = "https://arxiv.org/pdf/1110.6813v2"
#let gap = "https://arxiv.org/pdf/2609.03049v3"
#let tblhead(s) = text(weight: "bold", fill: blue)[#s]
#let tbl(..args) = table(stroke: (x,y) => (bottom: .38pt + rule),
  inset: (x: 7pt, y: 5pt), fill: (x,y) => if y == 0 {rgb("#edf4f3")}, ..args)

#paper-title([Components and regular sequences \ of power sums], author: [Daniel Campagnoli  #h(6pt)#text(size: 9pt)[#link("https://github.com/campers/ai-maths")[AI-generated mathematics, manuscript and Lean proofs]]])

#tag[Abstract.]For two distinct positive power sums in four variables we classify the irreducible components of their common zero set in complex projective space and compute their degrees. In $2d$ variables we characterize the sets of $d+1$ positive exponents that fail to give a regular sequence. After division by the gcd, the exceptional sets consist entirely of odd integers or are the gaps of a symmetric numerical semigroup. These classifications answer Conca, Singh and Soundararajan’s Remark 3.3(4) and Kumar’s Question 4.15. In four variables, Lean verifies the primality and normality criteria for $(p_2,p_b)$ with $b>2$ and the regularity criterion for triples of distinct positive powers.

= 1. Primality of pairs of power sums

Write $p_j=sum_(i=1)^N X_i^j$ in $R_N=CC[X_1,dots,X_N]$. In four variables any two distinct positive powers cut out a reduced complete intersection curve in $PP^3$. Conca, Singh and Soundararajan determined when its affine cone is normal. They asked when an irreducible cone can fail to be normal, giving a precise conjecture when one of the surfaces is a quadric.

#result[Theorem A.][For integers $0<a<b$, put $h=gcd(a,b)$, $u=a\/h$, $v=b\/h$. The ideal $(p_a,p_b)$ in $R_4$ is prime except in the following three cases.
+ Both $u$ and $v$ are odd.
+ $(u,v)=(2,5)$.
+ $(u,v)=(1,4)$ and $h$ is even.

Table 1 gives the components in all cases.]

For $a=2$ this excludes precisely $b=5$, $b=8$ and $b equiv 2 mod 4$. Together with #link(css+"#page=8")[Theorem 3.1 of Conca, Singh and Soundararajan], it follows that $R_4\/(p_2,p_b)$ is a domain that fails normality precisely for
$
 b=6k+5 quad "or" quad b=12k+8, quad k >= 1. quad "(1)"
$
This proves their #link(css+"#page=11")[Remark 3.3(4)]. #link(ku+"#page=26")[Kumar, Remark 4.10], had reduced (1) to primality in the first progression.

For $b=11$ the curve has eight nodes in one plane. If it were reducible, an intersection bound on the quadric would force that plane to contain an entire component. Among the exponents $6k+5$ with $k>=0$, only $b=5$ admits the plane conic as a component.

#pagebreak()

= 2. Component degrees and regular sequences

Let $C_(a,b)=V(p_a,p_b) subset PP^3$. In Table 1 put $m=h^2$. A pairing line satisfies two equations $X_j=xi X_i$, one for each pair of a partition of the four indices, with $xi^h=-1$ chosen independently in the two pairs. Each entry in the final column denotes the degree of one irreducible component. The columns account for the full degree $a b$.

#block(width:100%)[
#set text(size: 11.35pt)
#tbl(columns: (1fr,112pt,119pt), align:(left,center,center),
  table.header(tblhead[Normalized degrees and scale],tblhead[Pairing lines],tblhead[Other degrees]),
  [$(1,3)$], [$3m$], [None],
  [$(1,7)$ with $h$ even], [$3m$], [$2m, 2m$],
  [Other pairs of odd degrees], [$3m$], [$(u v-3)m$],
  [$(2,5)$], [0], [$2m, 8m$],
  [$(1,4)$ with $h$ even], [0], [$2m, 2m$],
  [All remaining pairs], [0], [$u v m$])
#note[*Table 1.* At $(a,b)=(2,14)$ the curve consists of twelve lines and two degree-eight components. Both components of degree eight lie above the same quartic.]
]

Three distinct power sums in four variables fail to form a regular sequence precisely when their common affine zero set has dimension two. Theorem B treats the corresponding problem in $2d$ variables. Let $A$ be a set of $d+1$ positive integers, $d>=1$, let $h=gcd A$, and write $A\/h={a\/h:a in A}$. A numerical semigroup is an additive submonoid of the nonnegative integers with finite complement. Its missing integers are its _gaps_. The genus is their number. The semigroup is _symmetric_ if, for its largest gap $F$, exactly one of $j,F-j$ belongs to it for each $0<=j<=F$.

#result[Theorem B.][In $R_(2d)$ the power sums indexed by $A$ fail to be a regular sequence if and only if the members of $A\/h$ are all odd or $A\/h$ is the gap set of a symmetric numerical semigroup of genus $d+1$.]

For $d=2$ the only additional gap set is ${1,2,5}$. This answers #link(ku+"#page=30")[Kumar, Question 4.15]. At $d=3$ both ${1,2,3,7}$ and ${1,2,4,7}$ occur. The latter is the gap set of $⟨3,5⟩$. Sections 3–6 prove Theorem A using one consequence of the independent argument in §§7–10.

== Prior results on primality and regular sequences

#link(ku+"#page=3")[Kumar’s Theorem B] settles primality for $(h,s h)$ and describes the components for $s=3,5$, and for $s=4$ with even $h$. We use an intersection bound on a surface before applying the coordinate power map. The pairs $(2,6)$ and $(4,12)$ in Table 1 split into lines and distinguish the two versions of the conjecture in reference 4.

#link(dz)[Dvornicich and Zannier, Theorems 4.1–4.2], identify the exceptional triple $1,2,5$ in the nondegenerate four-term case. Theorem B includes proportional coordinates and cancellations in $2d$ variables.

#pagebreak()

= 3. Singular points at coprime degrees

For $0<a<b$, dependent gradients force equal $(b-a)$th powers of all nonzero coordinates. For $a=1$ no entry can then vanish. Scaling one entry to 1 leaves finitely many choices. Each projective component has dimension at least one, hence meets the smooth locus of dimension one. This generically reduced complete intersection has no embedded primes, so is reduced. The same holds on the cone. Primality is therefore equivalent to irreducibility of the curve.

Until the covering step in §5 take $h=1$. Put $C=C_(u,v)$, $S=V(p_u)$ and $ell=v-u$. The surface $S$ is smooth. At a singular point scale the nonzero coordinates into the group $mu_ell$ of $ell$th roots of unity. Their $u$th powers sum to zero and raising to $u$ permutes $mu_ell$.

#result[Lemma 3.1.][All singularities of $C$ lie in $P=V(p_1)$. There are at most $3ell$ nodes of full support, all on pairing lines. At a cube triple with $3 divides ell$ the equation is $t^2+z^u=0$ and the missing coordinate cuts length two. At support two the germ is ordinary of multiplicity $u$ and each missing coordinate cuts length $u$. The last two types are smooth for $u=1$.]

#tag[Proof.]Two unit vectors summing to zero are opposite. Three form an equilateral triple. Four must form two opposite pairs, since a nonzero sum of two unit vectors determines the unordered pair. The inverse of the $u$th power permutation preserves opposite pairs when $ell$ is even, and takes cube triples to cube triples when $3 divides ell$. Thus the entries themselves sum to zero.

*Four entries.* Both degrees are odd. Write $delta x_i=x_i w_i$. The tangent hyperplane to the cone of $S$ is $sum x_i^u w_i=0$. On it the Hessian of $p_v-(v\/u)p_u$ is proportional to $sum x_i^u w_i^2$ with radical the scaling line. This gives a node. There are three pairings and at most $ell$ ratios per pairing.

*Two entries.* These are six placements of $(1,-1,0,0)$ up to scale, again with odd degrees. At $X_1=1$ eliminate $X_2$ near $-1$. The initial form $-(v\/u)(X_3^u+X_4^u)$ gives $u$ distinct tangents $X_4=xi X_3$, $xi^u=-1$. The choice $xi=-1$ gives the pairing line. Both missing axes are transverse to each tangent.

*Three entries with equal nonzero $ell$th powers.* If $3 divides ell$, there are eight points obtained by placing $(1,omega,omega^2,0)$, where $omega$ is a primitive cube root. There are none if $3$ does not divide $ell$. Put $lambda=omega^u$ and use local coordinates
$
 (1,omega(1+w),omega^2(1+y),s).
$
Solve $y=-lambda^(-1)w+O(w^2,s^u)$ on $S$. Substituting in $p_v-(v\/u)p_u$ gives
$
 - (v(v-u))/2 lambda^2 w^2 - v/u s^u + O(w^3,w s^u,s^(u+1)).
$
The critical point in $w$ is analytic of order at least $u$ in $s$. Shifting to this point and extracting roots of the two analytic units gives $t^2+z^u$, where $z$ is $s$ times a unit. For odd $u$ the germ has one branch. For even $u$ its two smooth branches have intersection multiplicity $u\/2$. For $u>2$ all branches are tangent to the $s$-axis. Setting $s=0$ gives length two. #qed

#pagebreak()

= 4. Intersection numbers on the Fermat surface

Let $D$ be an irreducible component of degree $r$, and write $H$ for the hyperplane class on $S$. The divisor $u D-r H$ is orthogonal to $H$, so its square is nonpositive by the Hodge index theorem (reference 8). Since $H^2=u$ and $C tilde.op v H$,
$
 I_D := D dot (C-D) = v r-D^2 >= v r-r^2/u. quad "(2)"
$
In particular, $I_D>=v r\/2$ if $r<=u v\/2$. Only singular points contribute.

== Exponents of opposite parity

Suppose $C$ splits and choose $D$ with $r<=u v\/2$. The only possible singularities are the cube triples. If $D$ is not contained in $P$, at most $r$ points of $D$ lie in $P$. We get $I_D<=u r\/2$, contradicting (2). For $u=1$ there are no singularities, already impossible.

A component in $P$ must meet another one by (2). At a cube triple with $u>2$, every branch has tangent along the $s$-axis and $d p_1$ is nonzero on that axis. At $u=2$ we have $d p_1=(omega-1)d w+d s$. Its kernel is a tangent line precisely when
$
 (v-2)omega+(omega-1)^2=(v-5)omega=0.
$
Thus only $(u,v)=(2,5)$ remains.

Write $e_j$ for the elementary symmetric functions. At $(2,5)$ Newton’s identities give
$
 4 p_5 = e_1(-e_1^4+10e_1 e_3-20e_4) quad "on" S.
$
The smooth conic $P inter S$ meets the quartic section at all eight nodes, since $e_4$ cuts out the eight distinct triples on the conic. They are transverse and exhaust the singular locus. Thus the degree-eight residual curve is smooth. It is irreducible by (2) applied to the divisor class $4H$ in place of $v H$.

#note[For $a=2$ and $b=6k+5$, the gcd is one. The conic occurs at $k=0$. For $k>=1$ the eight nodes remain, and the tangent calculation excludes a plane component. This proves primality for the first progression in (1) independently of the triple classification and the covering argument.]

#pagebreak()

= 5. Odd degrees and the pairing lines

Now let $u,v$ both be odd. With $h=1$ the three pairing lines lie on $C$. When $u=1$ every singular point is a node on at least one line. Removing the three lines leaves a smooth plane curve of degree $v-3$. It is irreducible by Bézout if $v>3$, and empty at $v=3$.

For $u>=3$ we use the following consequence of the argument in §8.

#result[Lemma 5.1.][For coprime odd integers $3<=u<v$, the only irreducible curves in $V(p_1,p_u,p_v) subset PP^3$ are the three pairing lines.]

In fact the affine component has dimension two and §8 groups the four coordinates into two cancelling pairs. Since one exponent is 1, both ratios are $-1$. No assertion about ideal membership is needed here.

Suppose at least two components remain after removing the lines. Choose one of degree $r<=u v\/2$ and call it $D$. Lemma 5.1 shows that $P$ cuts $D$ properly. At an ordinary $u$-fold point, if $j$ branches belong to $D$, the local contribution to $I_D$ is $j(u-j)$. This is at most $(u-1)j$ and at most $u^2\/4$. A node contributes at most one. A cube triple has just one branch, so contributes zero.

The length cut out on $D$ by $P$ at each of these points is at least the number of local branches of $D$. Every singular point belongs to $P$, which gives the first bound below. Counting all nodes and all six points with two nonzero coordinates gives the second.
$
 I_D <= (u-1)r, quad I_D <= 3ell + 6 u^2\/4. quad "(3)"
$
Combining the first with (2) gives $r>=u(ell+1)$. Using $I_D>=v r\/2$ we obtain
$
 u v (ell+1) <= 6ell+3u^2.
$
But $u v (ell+1)-6ell-3u^2 = u^2(ell-2)+ell(u(ell+1)-6)>0$ since $u>=3$ and $ell>=2$. This rules out a second residual component. Its degree is therefore $u v-3$. #qed

== Pullback under the coordinate power map

The finite map $pi_h:[X_i] mapsto [X_i^h]$ has degree $h^3$ on the torus. The curve $C_(a,b)$ is the pullback of $C$. No base component lies in a coordinate plane. Indeed the two sums in the other three coordinates have finite projective intersection by the same rank argument as in §3. Every component of the pullback dominates a base component by finiteness and purity.

Above a component $D$ with function field $K$, let $y_i=x_i\/x_4$ denote the three coordinate ratios. The algebra over its generic point adjoins $h$th roots of all $y_i$. It is separable of dimension $h^3$. Each field factor of degree $e$ gives one component of degree $e deg(D)\/h$, by pulling back a general hyperplane on $D$. Each pairing line lifts to $h^2$ distinct lines by factoring two binomials.

#pagebreak()

= 6. Coordinate sections and the two quartics

If each $x_i$ has a simple zero on $D$ at a smooth point of $D$ with all other coordinates nonzero, the generic algebra is a field. At such a zero, the completed local field is $CC((s))$. All units have $h$th roots there. After adjoining any of the other roots, the resulting field embeds in this completion, since their polynomials split there. An $h$th root of $y_i$ now has order $1\/h$. Its powers with exponents 0 through $h-1$ have distinct valuations modulo the integers. This gives degree $h$ at each step. The proof works for any zero order coprime to $h$.

== Simple zeros of the coordinate functions

Each coordinate section on all of $C$ has length $u v$. Apply the rank test in the three coordinates left in the section. The only possible nonsimple zeros have support two or are cube triples with $3 divides ell$. Write $epsilon=1$ if $3 divides ell$ and $0$ otherwise. Section 3 then gives the following numbers of simple zeros away from those points.
$
 u v - 4epsilon quad "(different parity)," quad u(v-3)-4epsilon quad "(both odd)."
$
In the odd case each of the three support-two points contributes $u$ and the lines have no other zeros. The first count is positive except at $(1,4)$. At $(2,5)$ both components pass through each cube triple, so the total length two splits as $1+1$. The second count is positive except at $(1,3)$, with no residual curve, and $(1,7)$. Every component under consideration is unique in its degree after removing the lines, hence permutation invariant. The count applies to each coordinate.

== Square roots on the exceptional quartics

On $p_1=0$ we have $p_4=2e_2^2-4e_4$ and $p_7=7e_3(e_2^2-e_4)$. Thus the outstanding cases are two smooth plane quartics, the latter after removing the three lines. Each coordinate vanishes twice at two distinct cube triples and nowhere else. This proves irreducibility of the pullback when $h$ is odd.

For $h=2k$ the product $y_1 y_2 y_3=e_4\/x_4^4$ is a square in $K$. No single $y_i$ is a square. Write $(x_i)_0=2D_i$. A square would give $D_i tilde.op D_4$, disjoint effective divisors of degree two. The canonical series is cut by lines on the plane quartic of genus three. Riemann–Roch gives $h^0(D_i)=h^0(K_D-D_i)=1$ since exactly one line passes through those two points. This excludes the equivalence. Each pair product has the square class of the remaining ratio, so adjoining the three square roots has degree four.

At each of the indicated zeros the three square roots lie in the completion. Above a zero of $x_i$ the root of $y_i$ has order one, while the others are units. The argument of the first paragraph now gives degree $k^3$ for their $k$th roots over the field of square roots. Each field factor thus has degree $4k^3$ out of $8k^3$, even if $k$ is even. There are exactly two components, each of degree $2h^2$. #qed

#pagebreak()

= 7. Dimension of the Jacobian rank locus

Fix a set $A$ of $d+1$ positive exponents and put $h=gcd A$. Let $I_A=(p_e:e in A)$ in $R_N$. #link(css+"#page=4")[Conca, Singh and Soundararajan, Theorem 2.3], prove uniform bounds $2d+1,2d+2,2d+3$ for regularity, reducedness and normality, respectively. We determine which lists fail one variable below each bound. The proof below also recovers the uniform bounds. Dimensions are now affine.

Let $Z$ be the subset of $V(I_A)$ on which $(e X_i^(e-1))_(e,i)$ has rank at most $d$. Put
$
 a=min A, quad b=max A, quad g=gcd{e-a:e in A}, quad q=g\/h,
$
$
 Delta = {(b-e)\/g:e in A, e<b}, quad M=max Delta, quad Gamma=⟨Delta⟩.
$
The semigroup $Gamma$ consists of all nonnegative integral combinations of $Delta$, including 0. The $d$ elements of $Delta$ have gcd 1.

#result[Theorem C.][For $N>=2d$ we have $dim Z<=d$. Equality holds precisely in one of the following cases. Here $z$ counts the zero coordinates and must vanish if $a=1$. A choice of $z$ satisfying either test suffices.

*Cancellation.* $q>1$ and $N-z$ is the sum of the lengths of $d$ nonempty vanishing sums of $q$th roots of unity. Both roots and sums may repeat.

*Full support.* $q=1$, $b\/g in.not Gamma$ and $N=L M+z$ for an integer $L>=1$.]

#block(width:100%)[
#set text(size:11.45pt)
#tbl(columns:(77pt,1fr), align:(center,left),
 table.header(tblhead[Variables],tblhead[Property equivalent to $dim Z=d$]),
 [$2d$], [The $d+1$ power sums fail to be a regular sequence.],
 [$2d+1$], [The quotient $R_N\/I_A$ fails to be reduced.],
 [$2d+2$], [The quotient $R_N\/I_A$ fails to be normal.])
#note[*Table 2.* When $N<=2d+2$ only sums of length two, three or four can occur. Length two or four is possible precisely for even $q$, and length three precisely for $3 divides q$.]
]

#tag[Proof of the dimension bound.]At the generic point of a component of $Z$ a nontrivial relation on the rows gives a polynomial $sum_(e in A) c_e T^(e-1)$ vanishing at every coordinate. Up to scale the coefficients have transcendence degree at most $d$. All coordinates are algebraic over them. This proves the bound, even on the whole rank locus.

#tag[Proof of Table 2.]Off $Z$ the Jacobian criterion gives dimension $N-d-1$, a lower bound on every component. For $N=2d$ the height is therefore too small exactly when $dim Z=d$. A list of homogeneous generators of the expected height in the polynomial ring is a regular sequence. For $N>=2d+1$ every component has the expected dimension by the bound on $Z$, and the complete intersection has nonregular locus $Z$. It is reduced exactly when generically reduced, and normal exactly when regular in codimension one, by the depth properties of complete intersections and Serre’s criterion. The cone is connected, so a normal quotient here is a domain. #qed

#pagebreak()

= 8. Roots of the generic relation

Let $W$ be a component of $Z$ of dimension $d$. Choose a nontrivial row relation as in §7 over $CC(W)$ and let $K$ be the field generated over $CC$ by its coefficient ratios. All coordinates are algebraic over $K$, so $K$ has transcendence degree $d$. A zero coefficient would leave at most $d-1$ independent ratios. On scaling the leading coefficient to 1 the other $d$ are independent. Remove $T^(a-1)$ and write
$
 H(T)=F(T^g), quad F(U)=U^M + sum_(delta in Delta) c_delta U^(M-delta).
$
The roots of $H$ are nonzero and simple, as seen by specializing to a binomial. They come in $M$ classes $r mu_g$. At least $d$ classes occur among the nonzero coordinates by transcendence degree. Coordinates can be zero only when $a>1$.

== Transitivity of the stabilizer

Take a splitting field of $H$ over $K$ containing the coordinates. For $d>=2$ the Galois group over $K(r)$ fixes $r mu_g$ pointwise and acts transitively on the other roots. We prove this special case of #link(dz)[Dvornicich and Zannier’s Theorem 2.1] directly. Eliminate the constant term using $H(r)=0$. The remaining $d-1$ coefficients and $r$ generate $K(r)$ and are independent. Divide by $T^g-r^g$ to obtain
$
 D_(M)(T)+sum_(delta in Delta, delta < M) c_delta D_(M-delta)(T),
 quad D_(j)(T)=(T^(g j) - r^(g j))/(T^g-r^g).
$
There is no common zero of these multipliers. A common zero would give a nontrivial root of unity $(T\/r)^g$ of order dividing all the indices, whose gcd is 1. Thus the polynomial is primitive and linear in the free coefficients over $CC(r)[T]$. It is irreducible, and monicity in $T$ gives irreducibility over the field with $r$ adjoined.

== Cancellation by stabilizer averaging

Suppose $q>1$. Then $g$ does not divide $a$. Average the equation $p_a=0$ over the stabilizer just described. Every term outside the class of $r$ averages to zero since a whole class has zero $a$th power sum. Inside the class each term is fixed. The terms in each occupied class must therefore cancel separately. When $d=1$ there is just one class and no averaging is necessary.

After division by $r^a$ the phases available in a class are precisely $mu_q$. Merge vanishing groups until $d$ remain. Conversely give the $d$ groups independent representatives and lift each phase to an $a$th power of a member of $mu_g$. The resulting coordinates solve all the equations since the exponents agree modulo $g$. Columns in each group are proportional, and permitted zero columns vanish. This proves both directions in the cancellation case.

#tag[Proof of Lemma 5.1.]For $A={1,u,v}$ with $u,v$ odd, $q=g=gcd(u-1,v-1)$ is even. A projective curve gives a cone of dimension two in $Z$, since full rank would give dimension one. There are at least two occupied classes and no zero coordinate. No singleton cancels, so the split is $2+2$. Within each pair $p_1$ forces opposite entries. #qed

#pagebreak()

= 9. Root multiplicities in the full-support case

Suppose $q=1$, so $g=h$ divides every exponent. Put $e_0=a\/g$ and $k=b\/g$. Let $r$ now denote a root of $F$ and $C_r$ the number of coordinates whose $g$th power equals $r$. Write $B=sum C_r$ and $Q=sum r^(e_0)$ over the roots of $F$. When $d>=2$ averaging the equation $p_a=0$ at a lift of $r$ gives
$
 C_r r^(e_0)+(B-C_r)(Q-r^(e_0))/(M-1)=0,
 quad (M C_r-B)r^(e_0)=(C_r-B)Q.
$
The power $r^(e_0)$ does not belong to the coefficient field. Otherwise all roots of $F$ would have the same $e_0$th power by transitivity. Indeed $F$ is irreducible by linearity in its constant term. All nonzero coordinates would then be proportional by roots of unity, contradicting transcendence degree $d>=2$. Since $Q$ is in the coefficient field, each $C_r=B\/M=L$ is a positive integer. This is immediate for $d=1$, where $M=1$.

Let $P_j$ be the $j$th power sum of all roots of $F$. As formal series,
$
 -sum_(j>=1) P_j t^j/j=log(1+sum_(delta in Delta) c_delta t^delta). quad "(4)"
$
Each representation $j=sum m_delta delta$ supplies a distinct monomial in the independent coefficients. Its coefficient on the right is $(-1)^(s+1)(s-1)!\/(product m_delta !)$, where $s=sum m_delta$. Hence $P_j$ vanishes exactly for $j in.not Gamma$. The required indices are $k$ and $k-delta$ for $delta in Delta$. They are all missing from $Gamma$ exactly when $k$ is missing.

Conversely, take $F$ with independent coefficients and, for each root, include $L$ coordinates whose $g$th powers are that root. Add any permitted zero coordinates. Equation (4) gives the desired vanishings. The polynomial $T^(a-1) F(T^g)$ gives a row relation after dividing the coefficients by their corresponding positive exponents. The coordinates recover the coefficients from their distinct nonzero $g$th powers, so their transcendence degree is $d$. This proves Theorem C. #qed

== A restriction on the span of the exponents

If $k in.not Gamma$, the images of $Delta$ and $k-Delta$ in $bb(Z)\/M bb(Z)$ are disjoint. Otherwise $k equiv s+t mod M$ for $s,t in Delta$. Since $s+t<=2M<k+M$, adding a nonnegative multiple of $M$ to $s+t$ gives $k$, a contradiction. In particular $M>=2d$.

For $d=1$ we have $M=1$ and $Gamma$ contains every nonnegative integer, so full support never occurs. In this case the normality row of Table 2 recovers the four-variable test of #link(css+"#page=8")[Conca, Singh and Soundararajan], including the input to (1). If $a=1$ failure requires $q$ even. For $a>1$ the option of one zero also permits $3 divides q$.

#pagebreak()

= 10. Symmetric numerical semigroups

Take $N=2d$. In the cancellation case every group must be a pair. Hence $q$ is even, equivalently all the normalized exponents are odd, since their gcd is 1 and $q$ is their difference gcd. Conversely choose independent $X_(2i-1)$ and set $X_(2i)=xi_i X_(2i-1)$ with $xi_i^h=-1$. This gives a family of dimension $d$.

In the full-support case $M>=2d$ forces $M=2d$, $L=1$ and $z=0$ in Theorem C. The residues of $Delta$ and $k-Delta$ therefore partition the classes modulo $M$. Both $k$ and $k-M$ are gaps in $Gamma$. For either $f=k$ or $f=k-M$ and $0<=j<=f$ exactly one of $j,f-j$ belongs to $Gamma$. Indeed every nonnegative integer in a $Delta$ residue belongs to $Gamma$, including zero. If $j$ is missing, its partner has such a residue. Both cannot be present since $f$ is missing.

The least positive member $m$ of $Gamma$ is at least three. A generator 1 is impossible. A generator 2 would make the gap $k$ odd. Some generator must then be odd by the gcd condition and is less than $k$, which would put $k$ in $Gamma$.

#result[Lemma 10.1.][Let a numerical semigroup have least positive element $m>=3$. Suppose $f>1$ is a gap and exactly one of $j,f-j$ is present for all $0<=j<=f$. Then $f$ is the largest gap.]

#tag[Proof.]The symmetry forces $f$ odd, with $f-1$ and $f-2$ present since 1 and 2 are missing. Thus $m<=f-2$. Suppose $f+t$ is the first later gap. Subtracting $m$ shows $1<=t<=m$. For every present $s$ in $[t,f]$ the integer $f+t-s$ is missing, so $s-t$ is present. Taking $s=m$ forces $t=m$. Descending now forces every member through $f$ to be divisible by $m$, contradicting the consecutive pair. #qed

Apply the lemma first to $k-M$. Since $k$ is a later gap, $k-M=1$. Apply it to $k$ to see that $k=2d+1$ is the largest gap. There are exactly $d$ positive nongaps through $2d$, namely $Delta$. Their reflections $k-Delta$ together with $k$ give all the gaps, precisely $A\/h$.

Conversely a symmetric semigroup of genus $d+1$ has largest gap $2d+1$. If $m>=3$ the gaps include 1 and 2, so $q=1$. Reflecting all gaps below the largest gives the positive nongaps through $2d$, which cannot generate $2d+1$. Theorem C applies. When $m=2$ the gaps are the odd numbers through $2d+1$, already treated by cancellation. Compare Grinfeld’s construction in reference 5. This proves Theorem B. #qed

== Regular triples in four variables

For $d=2$ a symmetric semigroup of genus three has largest gap 5. If its least positive member exceeds two, then 1 and 2 are the two smaller gaps. Theorem B therefore leaves just the all-odd lists and scaled copies of $1,2,5$. In particular, for even $s>=6$ and odd $t>=3$ the powers $p_1,p_s,p_t$ are regular in any order, as asked in #link(ku+"#page=30")[Question 4.15].

#pagebreak()

= 11. Redundant equations

For $N=2d$ list the degrees $a_1<dots<a_(d+1)$ and put $J=(p_(a_1),dots,p_(a_d))$. Nonregularity need not mean the last equation is redundant.

#result[Theorem D.][We have $p_(a_(d+1)) in J$ if and only if $A\/h$ is a symmetric gap set or the normalized list consists of $1,3,dots,2d-1$ and a larger odd degree. In every other nonregular case $I_A$ has associated primes of different heights.]

#tag[Proof.]Membership forces nonregularity. In the symmetric case of least positive nongap at least three, put $Y_i=X_i^h$ and write
$
 product_(i=1)^(2d) (1-Y_i t)=1+sum_(j=1)^(2d) B_j t^j.
$
Use (4) for the $Y_i$ modulo $J$. At a gap degree $j<=2d$ the coefficient of the logarithm is zero. A product of lower coefficients contributing to that degree must involve a gap degree by closure under addition of the nongaps. Induction gives $B_j=0$ at every such gap. In degree $2d+1$ the logarithm has no linear term and the same argument kills every product. Thus $p_(h(2d+1)) in J$.

Suppose now the normalized list is odd. Section 8 shows that every component of dimension $d$ in $V(I_A)$ pairs the coordinates. Each pair satisfies $X_j=xi X_i$ with $xi^h=-1$. Indeed the ratio makes every power equal to $-1$ at the listed degrees, and the normalized odd degrees have gcd one. Conversely these planes all occur and are distinct by taking independent representatives. Their number (see reference 7 for $A={1,3,5}$) is
$
 h^d (2d-1)!! = h^d product_(i=1)^d (2i-1).
$
Apply §7 to $d$ equations and $2d$ variables (immediate for one equation). Thus $J$ defines a reduced complete intersection of degree $product_(i=1)^d a_i$. The planes exhaust it exactly when the degrees agree, equivalently $a_i\/h=2i-1$ for every $i<=d$. Reducedness turns vanishing into membership.

Otherwise, if $I_A$ were unmixed its associated primes would be precisely these planes. Each is minimal over $J$ by dimension. As $J$ is radical, it localizes there to the maximal ideal, so $I_A$ does too. Unmixedness would make $I_A$ radical. Some odd integer below $2d$ must be missing, since otherwise the first $d$ degrees give equality. Let $l$ be the first missing one. Then $p_(h l)$ vanishes on all the planes and would belong to $I_A$. By homogeneity only lower degrees can contribute. Those together with $p_(h l)$ number at most $d$, so are regular in $2d$ variables by §7. This contradicts membership. #qed

For three degrees $a<b<c$ in four variables, the complete membership list is particularly short. We have $p_c in (p_a,p_b)$ exactly for $b=2a, c=5a$ or for $b=3a$ and $c\/a$ an odd integer. For instance $p_7 in (p_1,p_3)$ but $p_7 in.not (p_1,p_5)$, although neither triple is regular.

#pagebreak()

= 12. Fibres of weighted power sums

Take nonzero complex weights $w_1,dots,w_(2d)$ and target values $t_e$, $e in A$. Consider the fibre in $CC^(2d)$ given by
$
 sum_(i=1)^(2d) w_i X_i^e=t_e quad (e in A). quad "(5)"
$
A nonempty fibre has components of dimension $d-1$ or $d$. The first is the expected dimension. We use $a,h,g,q$ as in §7.

#result[Theorem E.][A component of dimension $d$ occurs if and only if every $t_e$ vanishes and one of the following holds.
+ The indices admit a pairing with $-w_i\/w_j in mu_q$ on each pair. When $q=1$ this means $w_j=-w_i$.
+ All weights agree and $A\/h$ is a symmetric gap set whose least positive nongap is at least three.]

#tag[Proof.]Scaling nonzero columns of the Jacobian leaves its rank unchanged, so the dimension argument in §7 applies. On a component of dimension $d$ the relation on the rows has the form $sum c_e X_i^(e-1)=0$ for every $i$. Multiply by $w_i X_i$ and sum. Then $sum c_e t_e=0$. The coefficients normalized by $c_b=1$ are otherwise independent over $CC$, forcing all targets to vanish.

When $q>1$ the averaging of §8 forces separate cancellation within each class, including the weights. At least $d$ classes occur, each requiring two indices. Thus there are exactly $d$ pairs, and in each pair $X_j=xi X_i$ with $xi in mu_g$ and $xi^a=-w_i\/w_j$. Conversely this prescription is possible under the first condition, since $mu_g$ maps onto $mu_q$ by the $a$th power. It realizes the required dimension.

When $q=1$ replace $C_r$ in §9 by the total weight in the class, including zero for a missing class. For $d>=2$ the same averaging gives $C_r=B\/M$ for every root. For $d=1$ the single class has weight zero by the equation. If all totals vanish we again have pairs. Otherwise all roots occur. The common nonzero weight total factors out, so $k in.not Gamma$ and $2d<=M<=2d$. There is just one index per class and the weights agree. Section 10 now gives the second condition and its converse. #qed

For example, the weights $(1,-1,2,-2)$ and exponents $1,2,3$ give the plane $(x,x,y,y)$ over the zero target. Equal weights with these exponents give no plane. Moving even one target off zero precludes excess dimension for either choice.

#tag[Four-term recurrences.]Let $f_1,f_2,f_3,1$ be rational functions on a complex irreducible curve with some $f_i$ nonconstant. If three distinct positive powers give zero with fixed nonzero coefficients, multiply all four functions by a new indeterminate. The resulting tuple has transcendence degree two, so the proof of Theorem E yields cancellation in pairs or equal coefficients and a scaled triple $1,2,5$. The pairing alternative is essential. For example $(t,-t,-1,1)$ with unit coefficients works at every odd degree.

#pagebreak()

= 13. Primality on the quadric by cancellation

The Lean proof uses annihilators in place of surface intersection theory. Use variables $X_0,dots,X_3$, set $Q=p_2$, $A=R_4\/(Q,p_b)$ with $b>2$, and put $q=b-2$. For $b=5,8$ or $4 divides q$, explicit factors give zero divisors. At $b=5$ use the factors in §4, and at $b=8$ use $e_2(X_0^2,dots,X_3^2) ± sqrt(2) product X_i$. For $b=2m$ with odd $m>1$, $X_0^2+X_1^2$ divides $p_b$ modulo $Q$. The complementary factor is the difference of the two divided sums $(x^(2m)+y^(2m))\/(x^2+y^2)$ on the coordinate pairs. It takes value $m$ at $(1,i,0,0)$. In each case neither factor vanishes identically on the quadric, and both have degree below $b$.

In the remaining cases put $H=p_1$ for odd $b$ and for $b=4$, and $H=p_4$ otherwise. Then $2 deg H<b$. By Theorem B we have a regular triple. Permuting the homogeneous sequence to put $H$ last gives a non-zero-divisor in $A$.

== Complementary annihilators

It suffices to exclude products $f g=0$ of nonzero homogeneous elements in $A$, by taking the lowest nonzero terms. Set $J=ann(f)$ and $K=ann(J)$, so $J=ann(K)$. On either chart $u=X_0+z X_1$, $z^2=-1$, the ring is a localization of a polynomial ring modulo one equation. Namely, on the quadric eliminate $X_0-z X_1$ using $u$. Factoring that last equation in the localized polynomial ring shows that $J,K$ are generated on the chart by complementary factors. By the product rule $J+K$ contains the derivatives of that equation there, including the tangent derivatives of $p_b$ divided by $b$,
$
 M_(i j)=X_i X_(j)(X_j^q-X_i^q).
$
In the formal proof a polynomial substitution $X mapsto u X-(Q\/2)(1,z,0,0)$ carries out the factorization before inverting $u$.

Modulo $J+K$ invert any nonzero chart coordinate $X_k$. The ratios $Z_i=X_i\/X_k$ satisfy $Z_(i)(Z_i^q-1)=0$. Chinese remaindering reduces to scalar choices of zero or $q$th roots of unity, even for a nonreduced quotient. Since $sum Z_i^2=0$, an inverse cyclotomic automorphism gives $sum Z_i=0$ if $q$ is odd. For $q=2$ the squares are zero or one, so a zero sum forces every scalar phase to vanish. For $q equiv 2 mod 4$ the nonzero squares have odd order, giving $sum Z_i^4=0$. The coordinate opens cover the two charts. Therefore the radical of $((J+K):H)$ contains both $X_0 ± i X_1$. Powers of each of $X_0,X_1$ carry $H$ into $J+K$.

== A regular sequence at the vertex

The pair $X_0,X_1$ is regular in $A$, since after setting both to zero the other two powers are coprime binary forms. Thus $J inter K=0$. Indeed this intersection annihilates $J+K$, so we may cancel $H$ and then the coordinate powers. To remove the same powers modulo $J+K$ we need a second argument.

#pagebreak()

= 14. Cancellation and integral closure

If $X_0 t=j+k$ and $X_1 t=j'+k'$ with summands in $J,K$ respectively, then $X_1 j-X_0 j' in J inter K=0$. Regularity gives $(j,j')=(X_0 c,X_1 c)$. Hence $c$ annihilates $K$ and $t-c$ annihilates $J$. This puts $t$ in $J+K$. Repeated cancellation gives $H in J+K$.

Write $H=U+V$ with homogeneous summands of its degree in $J,K$. In the polynomial ring their product belongs to $(Q,p_b)$. Since its degree is below $b$, it is a multiple of $Q$. The quadric is prime, so one summand vanishes in $A$. Thus $H$ belongs to one annihilator. Cancelling it gives $f=0$ or $g=0$, as required.

== Integral closure at cube triples

Suppose $A$ is a domain. If $3 divides q$, take a primitive cube root $z$ and the point $(1,z,z^2,0)$. Set $u=X_3$, $v=X_1-z X_0$ and $y=X_2-z^2 X_0$. In $2p_b-b X_0^q Q$ the constant and linear terms in $u,v,y$ vanish, and the two square coefficients each evaluate to $b(b-2)$. Use $Q=0$ to substitute for $(X_2+z^2 X_0)y$, after multiplying the equation by $(X_2+z^2 X_0)^2$. This gives $c v^2 + f u^2=0$ with $c$ equal to $-4b(b-2)$ at the chosen point. Hence $c v\/u$ is integral. At this zero of $u$ the tangent vector $(0,z^2,-z,0)$ kills $u$ but not $c v$, so $c v$ cannot be a multiple of $u$ in $A$.

== Trace over a polynomial subring

Now assume $3$ does not divide $q$. Fix two coordinates $x,y$. The other two generate a polynomial ring $B$ over which $A$ is finite. Indeed, write $x^2+y^2=r$ and $x^b+y^b=s$ in $B$. Both $x$ and $y$ are roots of a polynomial with leading coefficient two,
$
 cases((T^b-s)^2 + (T^2-r)^b & "for odd" b,
 T^b-s+(T^2-r)^(b\/2) & "for" 4 divides b.)
$
Finiteness gives algebraic independence of the other coordinates by dimension. For any integral fraction $w$, the ideal $D={a in A:a w in A}$ contains $x y(y^q-x^q)$ by the following case of the Jacobian conductor inclusion (reference 6). Let $G(s,t)=(s^b-t^b)\/(s-t)$ as a polynomial. Sum over field embeddings $sigma$ fixing the fraction field of $B$ the expression
$
 ((x+sigma x) G(y,sigma y)-(y+sigma y)G(x,sigma x)) sigma w.
$
After expansion each term is an element of $A$ times the trace of an integral element. Such a trace belongs to $B$ by integral closure. Only the inclusion contributes, since both rows of this determinant annihilate $(x-sigma x,y-sigma y)$. Its contribution is $2b x y(y^q-x^q)w$, proving the assertion.

In each localization $(A\/D)[1\/X_i]$ the nonzero squared phases have order coprime to 6. As in §13, $p_2=p_4=p_6=p_8=0$ there. Newton’s identities force $X_i^8=0$ there, so the localization is zero. Thus powers of $X_0$ and $X_1$ clear $w$, and the regular pair removes the powers. Indeed, if $X_0 t,X_1 t in D$, then $(X_0 t w,X_1 t w)=c(X_0,X_1)$ for some $c in A$. Hence $t w=c$. #qed

#pagebreak()

= 15. Formal proofs in four variables

The two statement files import only Mathlib. Each defines power sums over four indices and quantifies over the exponents. Neither file contains a proof.

== Quadric pairs

`CSSQuestion.lean` uses the quotient ring itself. Its predicate is the conjunction of being a domain and failing integral closure. The equivalence includes the lower limit $k>=1$ in both progressions. In `PrimePowers.lean` the theorem `PowerSum.answer_css` proves that equivalence. The intermediate results identify exactly the prime ideals and normal domains, with the first exponent fixed at 2. In particular `PowerSum.kumar_prime` asserts primality in the odd progression of (1). No normality theorem or numerical calculation is assumed. Sections 13–14 describe the algebra behind this proof.

== Regular sequences of three power sums

`KumarQuestion.lean` uses Mathlib’s regular sequence on the ring as a module over itself. This includes properness of the ideal. The final theorem `PowerSum.answer_kumar` in `FourPowers.lean` proves both implications in the four-variable case of Theorem B. Its proof uses the sparse trinomial and a separate calculation with four roots. The proof is independent of the numerical semigroup classification.

== Replaying the Lean proofs

With Lean 4.37.1 and the pinned Mathlib cache, the following command rebuilds the proofs in a clean directory, replays the exported terms and checks the axiom lists.

#block(inset:(x:9pt,y:9pt),fill:rgb("#edf4f3"),width:100%)[
  #set text(size:9.55pt)
  `LEAN_NUM_THREADS=4 python3 -I -B -W error formal/verify.py --powers`
]

Only propositional extensionality, classical choice and quotient soundness are permitted. As a control, Nanoda rejects the export if propositional extensionality is withheld. The proofs use no external numerical certificates. Compare `CSSQuestion.lean` with Remark 3.3(4) and `KumarQuestion.lean` with Question 4.15.

The full component table, the geometry in §§3–6 and the general forms of Theorems B–E have written proofs only.

== Finite-field check of Table 1

We projected 67 curves to the plane over $bb(F)_(1009)$ from $(1,7,13,41)$. The sample includes all 36 pairs $1<=a<b<=9$ and 31 further pairs. In every case the irreducible factors of the resultant had the degrees predicted by Table 1. The proof over $CC$ is independent of this calculation.

From the paper directory, run this command with Singular on the path to check the degrees against `experiments/power_sum_components.csv`.

#block(inset:(x:9pt,y:9pt),fill:rgb("#edf4f3"),width:100%)[
  #set text(size:9.55pt)
  `python3 -I -B -W error experiments/power_sum_components.py`
]

#pagebreak()

= References

#tag[1.]Aldo Conca, Anurag K. Singh and Kannan Soundararajan. #link(css)[Ideals generated by power sums]. _Revue Roumaine de Mathématiques Pures et Appliquées_ 70 (2025), 49–71. See Theorem 2.3 for the uniform bounds, Theorem 3.1 for normality, and Remark 3.3 for the conjecture and the exceptions in (1).

#tag[2.]Neeraj Kumar. #link(ku)[Prime ideals and regular sequences of power sum symmetric polynomials]. arXiv:1309.1098v2, 2026. Theorems 2.6 and 4.4, Proposition 3.1, Corollaries 3.2, 4.5 and 4.7, Remarks 4.8–4.11 and Question 4.15. The even progression in (1) and several rows and subfamilies of Table 1 are covered there.

#tag[3.]Roberto Dvornicich and Umberto Zannier. #link(dz)[Newton functions generating symmetric fields and irreducibility of Schur polynomials]. _Advances in Mathematics_ 222 (2009), 1982–2003. Theorem 2.1 gives a stronger group computation than the transitivity used in §8. Theorems 4.1–4.2 concern the same obstruction to independent equations. We make the pair cancellation of §12 explicit in applying the four-term conclusion.

#tag[4.]Neeraj Kumar and Ivan Martino. #link("https://doi.org/10.4418/2012.67.1.10")[Regular sequences of power sums and complete symmetric polynomials]. _Le Matematiche_ 67 (2012), 103–117. Parts 2 and 4 of Conjecture 4.6 have second degree $2m$ in print and $m$ in #link(km+"#page=9")[arXiv:1110.6813v2, Conjecture 4.9]. The printed conditions allow $(2,6)$ and $(4,12)$ respectively. The revised conditions exclude them.

#tag[5.]Pavel Grinfeld. #link(gap)[Power sums of the roots of gap polynomials irreducible numerical semigroups], arXiv:2609.03049v3, 2026, §§2–3. For a symmetric gap set the derivative construction gives the vanishing example of §10. Theorem B also proves necessity.

#tag[6.]Joseph Lipman and Avinash Sathaye. #link("https://www.ms.uky.edu/~sohum/ma561/affgeom/BrSkThm_Lipman_Sathaye.pdf#page=2")[Jacobian ideals and a theorem of Briançon–Skoda]. _Michigan Mathematical Journal_ 28 (1981), Theorem 2, p. 200. Section 14 proves the required conductor inclusion for the particular projections here.

#tag[7.]Piotr Pokora and Tomasz Szemberg. #link("https://arxiv.org/pdf/2606.18387v1#page=12")[A Pascal-type construction of the Segre cubic and the Cremona–Richmond configuration]. arXiv:2606.18387v1, 2026, p. 12. The fifteen planes for exponents $1,3,5$ in six variables are a special case of the odd part of §11.

#tag[8.]Aaron Landesman. #link("https://people.math.harvard.edu/~landesman/assets/surfaces-notes.pdf#page=12")[Surfaces notes], Stanford, 2019, Proposition 6.2. We use the Hodge index theorem on a smooth projective surface in (2).

#note[Daniel Campagnoli directed the project. AI agents developed the arguments and wrote the paper and code. Page 15 lists the theorems checked in Lean.]
