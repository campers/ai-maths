#import "layout.typ": *
#set document(title: "A counterexample to the starlike linearity conjecture of Simis and Ramos", author: "Daniel Campagnoli", date: none)
#show: layout
#set text(size: 12.1pt)
#set par(leading: .61em, spacing: .86em)
#let Sym = math.op("Sym")
#let Rees = math.op("Rees")
#let gr = math.op("gr")
#let ker = math.op("ker")
#let Spec = math.op("Spec")
#let char = math.op("char")
#let ann = math.op("ann")
#let R = $cal(A)$
#let Bx = $cal(B)$
#let J = $frak(d)$
#let Ext = $cal(E)$
#let book = "https://doi.org/10.1515/9783110640694"

#paper-title([#text(size: 23.25pt)[A counterexample to the starlike \ linearity conjecture of Simis and Ramos]], author: [Daniel Campagnoli  #h(6pt)#text(size: 9pt)[#link("https://github.com/campers/ai-maths")[AI-generated mathematics, manuscript and Lean proofs]]])

#tag[Abstract.]Over every field we construct a geometrically reduced algebra whose defining ideal has a squarefree quadratic initial ideal. The map from the symmetric algebra of differentials to the tangent star algebra is an isomorphism on every fiber. Its kernel contains a nonzero element of symmetric degree four and base degree one. We compute this kernel and the kernel of the corresponding map to the Rees algebra of the diagonal. Both have square zero. A cubic generator of the tangent star kernel occurs precisely in characteristic two.

= 1. Starlike linearity of quadratic algebras

Let $R$ be a finitely generated commutative algebra over a field $k$. Put $Bx=R ⊗_k R$ and let $J$ be the kernel of multiplication. The identification $Omega_(R\/k) ≃ J\/J^2$ gives a graded surjection
$
 pi: S=Sym_R Omega_(R\/k) ↠ G=gr_J Bx
      = ⨁_(p≥0) J^p \/ J^(p+1). #h(1em) (1)
$
In #link(book)[Simis and Ramos, Notation 10.2.1 and Definition 10.2.3], $k$ is perfect and $R$ reduced. They call $R$ _starlike linear_ if $pi$ is an isomorphism, and _set-theoretically starlike linear_ if $pi$ induces an isomorphism of reduced rings. Conjecture 11.2.15 on p. 378 asks whether the latter condition suffices when the defining ideal admits a Gröbner basis of quadratic forms.

#result[Theorem 1.][Let $R=k[a,b,c,d,e,z,w,t]\/I$, where
$
 I=(a b,c d,b z,c z,a w,d w,z w,a e-t z,b e-t w). #h(.9em) (2)
$
The displayed quadrics form a Gröbner basis for lexicographic order with $e$ first. The algebra is geometrically reduced. Map (1) induces an isomorphism on reductions and has nonzero kernel.]

The four irreducible components have dimensions $4,4,3,3$. Conjecture 11.2.15 allows unequal dimensions. This example does not settle the equidimensional or integral cases.

The quartic in §2 vanishes in every fiber of (1). For the ordinary diagonal, the first nonlinear relation has order three in every characteristic (Theorem 2).

#note[Sections 2–3 prove Theorem 1. Section 9 describes its Lean proof. The calculation of the two kernels in §§4–8 is independent of Lean.]

#pagebreak()

= 2. Nine quadrics and a quartic in the kernel

Start with the ideal $(a b,c d,a c e,b d e)$. Replacing $a e,b e$ by $t z,t w$ converts the two cubic generators to quadrics. After inverting $t$, (2) recovers the original quotient with a free invertible variable. The relations $b z,a w,z w$ resolve the overlaps of the quadratic rules. The proof below also covers $t=0$.

== A squarefree initial ideal

The two nonmonomial leading terms are $a e,b e$. Pairs of monomials and pairs with relatively prime leading terms need no check. The other five S-polynomials are, up to sign,
$
  t b z, quad t w z, quad t a w, quad t z w, quad t(a w-b z).
$
The monomials in (2) reduce each to zero. The initial ideal is squarefree, so a nonzero normal form cannot have a power in $I$. Indeed its leading monomial would then have a power in the initial ideal and would itself belong to that ideal. The argument applies after any field extension.

The four components of $X=Spec R$ are
$
 U: b=c=w=0, quad a e=t z, & quad V: a=d=z=0, quad b e=t w, \
 F: b=d=e=z=w=0, & quad H: a=c=e=z=w=0.
$
When $z$ or $w$ is nonzero the point belongs to $U$ or $V$, respectively. Otherwise use $a b=c d=a e=b e=0$. Each of the first two components is a determinantal hypersurface in a five-space. The last two are three-planes. All four are irreducible and incomparable.

== Evaluation over the dual numbers

Write $x$ for the first endpoint and $y$ for the second. In $S$ denote the differentials of $a,b,c,d,e,z,w,t$ by $A,B,C,D,E,Z,W,T$. They satisfy the directional derivatives of (2). Under (1) they map to the classes of $h_i=y_i-x_i$. Put
$
 P=(a C+c A) B D E, quad M=a c B D E, quad N=A B C D E. #h(.8em) (3)
$
At both endpoints $a b=c d=a c e=b d e=0$. Hence
$
 a c h_b h_d h_e=y_a y_c h_b h_d h_e=0.
$
For example the first product reduces to $a c y_b y_(d)(y_e-e)$, and the other follows by swapping endpoints. Subtraction gives $P(x,h)=-h_a h_b h_c h_d h_e in J^5$. Thus $pi(P)=0$ in degree four. Also $pi(M)=0$ in degree three.

In $k[epsilon]\/(epsilon^2)$ take
$
 (a,b,c,d,e,z,w,t)&=(epsilon,-epsilon,0,0,0,0,0,1), \
 (A,B,C,D,E,Z,W,T)&=(1,1,1,1,1,epsilon,-epsilon,0).
$
The nine equations and their derivatives vanish, but $P=epsilon eq.not 0$. Thus the map fails to be injective in every characteristic.

#pagebreak()

= 3. Equality after reduction

Pass to an algebraic closure. Formation of (1) commutes with extension of the field, and nilpotence descends. The fiber of $Spec S$ at $p in X$ is the tangent space $T_p X$. Two arcs based at $p$ give a point of $Spec G$ with vector the difference of their velocities. Indeed their map $Bx → k[[s]]$ sends $J$ into $(s)$. Take associated gradeds and set the class of $s$ equal to one. The fiber of $Spec G$ is closed in $T_p X$, so a dense set of differences suffices.

On a cone, radial arcs from zero realize sums by negating one endpoint. In particular a union of two complementary coordinate spaces works at zero and is smooth elsewhere. The chart isomorphisms transport velocities linearly. Free factors supply arbitrary velocities. We use the symmetry $(a b)(c d)(z w)$ on labels.

#tag[Open charts.]For $a eq.not 0$ eliminate $b=w=0$ and $e=t z\/a$. The remaining equations $c d=c z=0$ give a complementary pair. For $z eq.not 0$ eliminate $b=c=w=0$ and $t=a e\/z$, giving a smooth chart. Symmetry covers $b,w$. For $e eq.not 0$ eliminate $a=t z\/e,b=t w\/e$. All cross products of $(c,w)$ with $(d,z)$ vanish, with $e,t$ free.

#tag[The $t$ chart.]For $t eq.not 0$ use the five-letter cone of §2. At zero the coordinate spaces on $a,d,e$ and on $b,c$ are complementary and contained in it. On the part still unexamined where $c eq.not 0$, eliminate $d=0$ and use $a b=a e=0$. Symmetry covers $d eq.not 0$.

#tag[The residual axes.]On the punctured $c$-axis eliminate $d=z=0$, so $D=Z=0$. The transverse cone is given by $a b=a w=a e=b e-t w=0$. For $W eq.not 0$ choose the point with $a=0$ and $(b,e,w,t)=(B,E,W,B E\/W)$. Add $(a,b,e,w,t)=(A,0,0,0,T-B E\/W)$ and take $C$ freely. Interchanging the labels covers the $d$-axis.

#tag[The origin.]Here the tangent space is the full eight-space. Assign $A,D,Z$ to a point of $U$ and $B,C,W$ to one of $V$. Split $E,T$ between them by solving
$
 A E_1-Z T_1=0, quad B E_1-W T_1=B E-W T .
$
The determinant $B Z-A W$ is nonzero on a dense open set of directions. Hence the closed immersion $Spec G → Spec S$ contains every closed point. The Nullstellensatz gives equality after reduction. This completes Theorem 1. #qed

== Injectivity on each fiber

For any point $p$ with residue field $k(p)$, the ring $S ⊗_R k(p)$ is a polynomial ring on the vector space $Omega_(R\/k) ⊗_R k(p)$. Each element of $ker pi$ maps to zero in it by nilpotence. By right exactness, $S ⊗_R k(p) → G ⊗_R k(p)$ is an isomorphism. The induced map from $(ker pi) ⊗_R k(p)$ into the fiber of $S$ need not be injective, so the tensor product can be nonzero.

The Lean proof constructs polynomial arcs for the exceptional directions as well. At zero replace $B,Z$ by $B+s,Z+s$ in the system. Its determinant $Delta(s)$ is monic. Multiply both summands by $r=s Delta(s)$ and negate the first. On the punctured $c$-axis use $W+s$ in place of $Delta(s)$ for the transverse cone. The endpoints are polynomial and their difference divided by $r$ specializes at zero to the desired vector. In $gr_((r)) k[s] ≃ (k[s]\/(r))[eta]$ set $s=0,eta=1$. This works over finite fields.

#pagebreak()

= 4. Two square-zero kernels

Keep $P,M,N$ from (3). Use the order grading in which base coordinates have order zero and capital letters have order one. Let $L=ker pi$. The map to the Rees algebra has kernel
$
 K=ker(Sym_Bx J ↠ Rees_Bx J), quad
 Rees_Bx J=⨁_(p≥0) J^p s^p.
$
To compute $K$ we extend the grading to negative orders. For the nine quadrics $f$ in (2) set
$
 Ext=k[x,v,u]\/(f(x),delta f), quad
 delta f=(f(x+u v)-f(x))\/u, quad y=x+u v.
$
Here $v=(A,B,C,D,E,Z,W,T)$, $u$ has order $-1$, and division is performed before passing to the quotient. The product rule $delta(f g)=f(x)delta g+g(y)delta f$ allows us to use all elements of $I$.

#result[Theorem 2.][Set $Lambda=k[t,T,A,B,C,D,E]$ and $hat(P)=delta(a c) B D E=P+u N$. As modules over $Lambda$, the kernels satisfy
$
 K&=Lambda hat(P) ⊕ Lambda M, && u hat(P)=-2M, quad u M=0, \
 L&=Lambda P ⊕ (Lambda \/ 2 Lambda) M, && K^2=L^2=0.
$
The same formulas hold over every commutative coefficient ring.]

Over a nonzero ring, $K$ starts in order three. The first order of $L$ is four if $2$ is a unit and three otherwise. Over fields the cubic occurs exactly in characteristic two. Both generators have total degree five with $u$ of total degree zero.

== Specialization of the Rees kernel

Over $R$ adjoin differences $h=y-x$. Let $J_0=(h)$ and $U_0=(f(x+h))$ in $R[h]$, so $U_0 subset.eq J_0$, $Bx=R[h]\/U_0$ and $J=J_0\/U_0$. The variable ideal $J_0$ is of linear type. In a fixed product in the $h_i$, all choices of the factors assigned to the symmetric slots are connected by exchanges $h_i v_j=h_j v_i$. Distinct products are independent over $R$. Quotienting by $U_0$ in the coefficient and linear slots therefore gives
$
 Sym_Bx^p J ≃ J_0^p \/ U_0 J_0^(p-1) quad (p≥1).
$
Indeed, the degree-$p$ relation from a member of $U_0$ in a linear slot ranges over $U_0 J_0^(p-1)$. This already includes $U_0 J_0^p$ from the coefficient slots.

Before imposing divided differences, $h=u v$ identifies the polynomial ring $R[v,u]$ with $R[h][u,J_0\/u]$. A divided difference becomes $f(x+h)\/u$. Its multiples give the same relations. Thus $Ext_(≥0) ≃ Sym_Bx J$ as graded rings, with $v_i$ the symbol of $h_i$ and $u v_i=h_i$ in degree zero. In orders $p≤0$ one has $u^(-p) Bx$. Inverting $u$ gives $Bx[u,u^(-1)]$ and the image is $Bx[u,J\/u]$. Hence $K$ is the $u$-power torsion of $Ext$. Reducing modulo $u$ gives (1). Injectivity of $u$ on the image gives $L=K\/u K$. See [7, §3] and [6, §2.2] for this downgrading map.

#pagebreak()

#set par(leading: .57em, spacing: .79em)
= 5. Bipartite degeneration after deleting $F$

To prove that $S^* = S\/(P,M)$ maps isomorphically to $G$, compare Hilbert series $H$ with all base and differential variables of degree one. The diagonal filtration terminates in each total degree, hence $H_G=H_R^2$.

== Hilbert series for bipartite initial ideals

Suppose the initial ideal of a homogeneous quotient $R_0$ is the edge ideal of a bipartite graph. The symmetric algebra of differentials then has Hilbert series $H_(R_0)^2$, including for disconnected graphs.

First take the edge ring itself. In a fixed multidegree, replace each label by as many positions as its multiplicity. Join all positions over adjacent labels. In a surviving monomial of the tensor square, the two ends of each edge must be on opposite sides. A connected component containing an edge gives two choices. An isolated label of multiplicity $m$ gives $m+1$ choices.

In the symmetric algebra, mark the positions carrying a base letter. An edge forbids two marked ends. A single mark can slide across the edge with a sign change, by the differentiated relation. Choose two marked positions at minimum distance. The interior of a shortest path is unmarked. Slide until the marks are adjacent, giving zero. Two copies of one label have distance two through any neighbor. The remaining words are spanned by the unmarked word and one fixed single-mark word. Isolated labels contribute $m+1$ choices as before. Thus the dimension is bounded above by the dimension of the tensor square. Surjectivity onto the associated graded gives the reverse bound.

For the general quotient take a weight selecting the leading terms on a finite Gröbner basis. Give a differential the weight of its base variable. The initial equations of the tangent presentation then include the edge monomials and their directional derivatives. This bounds its Hilbert series coefficientwise by that of the graph presentation. The tensor square has unchanged series. Surjectivity again forces equality. This applies to a quadratic Gröbner basis of forms of bidegree $(1,1)$ for a partition of the variables.

== Lexicographic order on the quotient

Set $alpha=a c$, $lambda=a C+c A$ and $R'=R\/(alpha)$. This removes the component $F$ of §2. With lexicographic order $z$ first and $b$ second, use the rules $t z → a e$ and $b e → t w$. The overlaps of $t z$ with $b z,c z,z w$ reduce by $a b,a c,a w$, respectively. The overlaps of $b e$ with $a b,b z$ reduce by $a w,z w$. There are no other overlaps between a binomial and a noncoprime leading term. The leading graph now has parts
$
 {a,d,z,e} quad "and" quad {b,c,w,t}.
$
The preceding argument gives $H_(S^*\/(alpha,lambda))=H_(R')^2$, since $P=lambda B D E$ and $M=alpha B D E$. Adjoining $b d$ too removes $H$, leaving the graph bipartite. Its overlap with $b e$ reduces by $d w$. Thus $U union V$ has full comparison. In the initial graph of §2 the triangle on $a,b,e$ prevents this argument. Its three endpoint differences multiply to zero in the tensor square, while the differential product survives at zero.

#pagebreak()

#set par(leading: .61em, spacing: .86em)
= 6. Hilbert series of the cyclic subquotients

From the first Gröbner basis,
$
 H_R=(1+4s+s^2-2s^3)/(1-s)^4, quad
 H_(R')=H_R-s^2/(1-s)^3=(1+4s-s^3)/(1-s)^4 .
$
For the first formula substitute $r=s\/(1-s)$ into the independent-set polynomial
$
 (1+r) ((1+2r)^2+2r(1+r)^2+r(1+4r+2r^2)).
$
The factor $1+r$ accounts for $t$. The terms in parentheses separate sets avoiding $e,z,w$, sets containing $z$ or $w$ but avoiding $e$, and sets containing $e$. For the second formula, $a c$ is free over $k[a,c,t]$ by restriction to $F$, and $b,d,e,z,w$ kill it.

== An upper bound by spanning monomials

In $S^*$ put $N_0=(alpha)$ and $N_1=(alpha,lambda)\/(alpha)$. Both are cyclic with generator in degree two. On both, $b,d,e,z,w$ act by zero. For the second module differentiate the five annihilations of $alpha$ and work modulo $alpha$. On both generators one can also discard the multiples of
$
 a B, quad c D, quad a W, quad c Z, quad Z W, quad B Z, quad D W, quad B D E. #h(1em) (4)
$
Use edge derivatives for the first four, modulo $alpha$ on $N_1$, and $P,M$ for the last. For example $a B lambda=-a b A C+alpha A B$. For the middle three,
$
 alpha Z W&=-a z C W=a w C Z=0, \
 alpha B Z&=-b c A Z=c z A B=0, \
 alpha D W&=-a d C W=a w C D=0.
$
On $lambda$ the three products give $-A C$ times $w Z+z W,b Z+z B,w D+d W$, respectively. The remaining mixed equations are
$
 t W=b E+e B-w T, quad t Z=a E+e A-z T .
$
Thus $t W$ kills each module and $t Z$ acts as $a E$. Exclude $t Z$ by decreasing the $t$ exponent. Finally discard $a c E$ on $N_0$ since $a c E=-e lambda$ and $e alpha=0$. Discard $a c$ on $N_1$.

== Monomial counts by divisibility by Z and W

Without $Z,W$, nine variables remain. Avoiding the two disjoint pairs $a B,c D$ gives $(1+s)^2\/(1-s)^7$ before shifting degrees. Remove $s^3\/(1-s)^7$ for $B D E$ since $a,c$ are then absent. Remove another $s^3\/(1-s)^7$ for $a c E$ on $N_0$, or $s^2\/(1-s)^7$ for $a c$ on $N_1$. These exclusions are disjoint. With $Z$ present, $W,c,B,t$ are absent. With $W$ present, $Z,a,D,t$ are absent. Each case contributes $s\/(1-s)^7$ before the shift.

The resulting bounds are $H_(N_0) ≤ s^2 H_R\/(1-s)^3$ and $H_(N_1) ≤ s^2 H_(R')\/(1-s)^3$. Consequently
$
 H_R^2=H_G ≤ H_(S^*) = H_(R')^2+H_(N_0)+H_(N_1) ≤ H_R^2.
$
Here $H_R-H_(R')=s^2\/(1-s)^3$. This proves $L=(P,M)$ using only spanning in (4). #qed

#pagebreak()

= 7. Relations before specialization

We work in $Ext$ and initially take the coefficient ring to be a field. For any monomial generator $x_i x_j$ of (2), one has $x_i v_j=-y_j v_i$ and $y_i v_j=-x_j v_i$. Put
$
 hat(lambda)=delta(a c), quad Q=hat(lambda) B D, quad Q'=delta(b d) A C.
$
Thus $hat(P)=Q E$. Expansion gives
$
 Q+Q'=C D delta(a b)+A B delta(c d)=0.
$
Apply the product rule to $a c e$ and $b d e$. Using the edge identities to exchange the two endpoint factors in the second line gives
$
 M&=-y_e Q, \
 y_a y_c B D E&=b d A C E=-y_e Q'=-M.
$
Subtract $M$ from the second line. Since $y_a y_c-a c=u hat(lambda)$, we obtain $u hat(P)=-2M$. Also $a c B D=A C y_b y_d$, so $a c B D(y_e-e)=0$, or $u M=0$. Both proposed generators therefore belong to $K$.

== Action of the coordinates on the two generators

For $i=a,b,c,d,e$ the relations are
$
 x_i hat(P)=v_i M, quad x_i M=0. #h(1em) (5)
$
Indeed $a hat(lambda) B=a C y_a B+a c A B=a c A B$. Exchange $(a,b)$ with $(c,d)$ for $c$. Use $hat(P)=-Q' E$ and $b d A C E=-M$ for $b,d$. Finally $e hat(P)=y_e Q E-u E hat(P)=-E M+2E M$. For $M$, the letters $b,d,e$ kill $a c$. Also $a M=-a c y_b A D E=-u A M=0$, and likewise for $c$.

The four variables $z,w,Z,W$ kill both generators. For $hat(P)$ multiply
$
 z hat(lambda)=z y_a C, quad Z hat(lambda)=(y_a Z-y_z A) C
$
by $B$ and use $z B=-y_b Z$, $y_a B=-b A$, $y_z B=-b Z$. Similarly multiply $w hat(lambda)=w y_c A$ and $W hat(lambda)=(y_c W-y_w C) A$ by $D$. On $M$ use $c z=a w=0$, $c Z=-y_z C$, $y_z B=-b Z$, $a W=-y_w A$ and $y_w D=-d W$.

It follows that $M^2=hat(P) M=0$ and $hat(P)^2=B D E (A C M+C A M-2A C M)=0$. Since $L=(P,M)$, we have $K=(hat(P),M)+u K$. Since $K$ is the $u$-power torsion in a Noetherian ring, the ascending chain of annihilators stabilizes. Thus a single power kills $K$. Iteration followed by (5) proves $K=Lambda hat(P)+Lambda M$.

The generator bound uses $L=(P,M)$ from §6. Nilpotence alone gives no bound on the degrees of the generators. If 2 is invertible, the cubic $M=-u hat(P)\/2$ vanishes in $K\/u K$.

#pagebreak()

= 8. Linear independence and base change

Work over $Lambda[1\/t]$ and adjoin $p,q,u$ with
$
 (p,q,u)^3=0, quad p^2=-u p, quad q^2=-u q, quad
 u^2=-2 p q-u(p+q).
$
In degree two the three monic rules eliminate distinct squares, leaving $p q,u p,u q$ free. Put
$
 a=A p, quad b=-B(p+u), quad c=C q, quad d=-D(q+u), quad e=E q.
$
Take $z=a e\/t,w=b e\/t$ and
$
 Z=(a E+e A+u A E-z T)\/(t+u T), \
 W=(b E+e B+u B E-w T)\/(t+u T).
$
Both denominators are units. The binomials and their divided differences vanish by construction. The equations $a b,c d$ and their divided differences vanish by the square rules. The cubics $a c e,b d e$ vanish by truncation. Their divided differences, after factoring out $A C E,B D E$ respectively, are
$
 p q+(p+q+u)(q+u), quad p q-(p+q+u) q,
$
both zero. Apply $delta$ in the polynomial ring before substitution, since $u$ is nilpotent here. For example $t c z=a c e-c(a e-t z)$ gives $c z=0$ and $y_t delta(c z)+T c z=0$. Likewise $t d w,t b z,t a w,t^2 z w$ equal $b d e,a b e,a b e,a b e^2$ modulo the two binomials. The product rule kills their differences and $y_t$ is a unit. This verifies the assignment.

The images $hat(P)=N(p+q+u)$ and $M=N p q$ are independent over $Lambda$. Multiplication by the monomials $t,N$ is injective even over a coefficient ring with zero divisors. This proves the direct sum for $K$. Now $u K=2 Lambda M$ gives the formula for $L$.

== Base change from the integers

The same spanning proof works first over $ZZ$. In every total degree the endpoint ring is free by monic division, and the associated graded has the same rank. In §5 give $z,b$ weights $3,2$, the rest weight one and differentials the same weights. The graph reductions lift integrally with strictly lower weight errors. Induction on weight therefore gives the same spanning bound. The bounds of §6 now give a surjection onto $S^*$ from a free group of exactly the rank of $G$. The composite onto $G$ has zero kernel, so both groups are free and $S^* → G$ is an isomorphism. This proves the spanning assertion needed in §7 over $ZZ$ as well.

The diagonal filtrations split degree by degree over $ZZ$ since their successive quotients are free. Thus the powers and associated graded commute with arbitrary base change. The extended Rees algebra is free as an abelian group, being a sum of copies of endpoint groups and their diagonal powers. Thus tensoring preserves the kernel sequences defining $K$ and $L$, using freeness of $G$ for the latter. This proves Theorem 2. #qed

#tag[Support over a field.]By (5), $frak(q)=(a,b,c,d,e,z,w,Z,W)$ satisfies $frak(q)^2 L=0$. The quotient $S\/frak(q)$ is $Lambda$. An element outside $frak(q)$ acts on the free $Lambda$-module $L$ by $s+q$ with $0 eq.not s in Lambda$, $q^2=0$. This is injective since $(s-q)(s+q)=s^2$. Thus $sqrt(ann_S L)=frak(q)$. Its image on the base is exactly the $t$-axis.

#pagebreak()

#set text(size: 11.8pt)
#set par(leading: .54em, spacing: .71em)
= 9. Related examples and formal proof

== Cubic monomials and Hankel minors

Simis and Ramos [1, Exercise 10.3.11] ask for a separation on five forbidden triples. Those equations are cubic. Exercise 10.3.8 and the earlier example in [2, Example 5.22] involve the first-column minors of a Hankel matrix. Those generators are quadratic, but no linear change of coordinates gives a quadratic Gröbner basis.

Indeed put $q_1=a c-b^2$, $q_2=a d-b c$, $q_3=a e-b d$. The ideal has height two by coprimality of $q_1,q_2$ and containment in $(a,b)$. In a linear syzygy $sum l_i q_i=0$, the coefficient of $e^2$ makes $l_3$ independent of $e$. The coefficient of $e$ then makes a constant combination of $q_1,q_2$ divisible by $a$. Reducing modulo $a$ shows both constants vanish, hence $l_3=0$. Coprimality finishes. Thus the ideal has dimension 15 in degree three. A quadratic initial ideal would need three monomials with 15 distinct linear multiples. They would be pairwise coprime, giving height three. Compare [3, Corollary 4.3] on linear syzygies. By [4, Corollary 2.7] this quotient is non-Koszul since the ideal is not a complete intersection and admits no linear syzygy.

For graphs [1, 11.2.14] treats reduction and 11.2.16–17 give special positive cases. Proposition 11.3.8(ii) transfers linear type from graded initial ideals. Section 5 supplies the general bipartite case directly. For nilpotence see [7, Theorem 3.2], [6, Theorem 2.2.2] and [5, Proposition 4.1].

== Lean proof of Theorem 1

#set text(size: 11.6pt)
#set par(justify: false, leading: .5em)
Lean 4.37.1 checks Theorem 1 in `formal/star/StarComparison.lean`. The theorem `StarExample.quadratic_counterexample` uses the symmetric algebra of Kähler differentials and $Rees(J)\/J Rees(J)$. The map is uniquely specified on coefficients and their differentials. The Gröbner proof separates normal monomials on the components. Apply the field theorem over each extension for geometric reducedness. Sections 4–8 give the written proof of Theorem 2. Neither proof uses `experiments/quadratic_star.py`.

The proof export for Theorem 1 passed the Lean kernel, Con-Ron, Con-Leche and Nanoda. The declaration lists use only propositional extensionality, classical choice and quotient soundness. The full command is `python3 -I -B -W error formal/verify.py --star`, with installation instructions in `formal/star/README.md`.

#note[Daniel Campagnoli directed the project. AI agents developed the arguments and wrote the paper and code.]

== References

#block[
#set text(size: 10.4pt)
#set par(justify: false, leading: .42em, spacing: .48em)
[1] A. Simis and Z. Ramos, #link(book)[_Graded Algebras in Algebraic Geometry_], De Gruyter Expositions in Mathematics 70 (2022), pp. 341–343, 357–358, 377–380, 386.

[2] A. Simis, #link("https://www.researchgate.net/publication/266341723_Algebraic_aspects_of_tangent_cones")[_Algebraic aspects of tangent cones_], Matemática Contemporânea 7 (1994), 71–127. Numbering follows the enlarged text.

[3] P. Mantero and M. Mastroeni, #link("https://arxiv.org/abs/1910.01674")[_Betti numbers of Koszul algebras defined by four quadrics_], Proposition 4.2 and Corollary 4.3.

[4] M. Mastroeni, #link("https://arxiv.org/abs/1801.00763")[_Koszul almost complete intersections_], Corollary 2.7.

[5] A. Simis, B. Ulrich and W. V. Vasconcelos, #link("https://doi.org/10.1515/crll.1997.483.23")[_Tangent star cones_], J. reine angew. Math. 483 (1997), 23–60.

[6] W. V. Vasconcelos, #link("https://doi.org/10.1017/CBO9780511574726")[_Arithmetic of Blowup Algebras_], London Math. Soc. Lecture Note Ser. 195 (1994), pp. 32–34.

[7] J. Herzog, A. Simis and W. V. Vasconcelos, #link("https://doi.org/10.1016/0021-8693(82)90034-5")[_Approximation complexes of blowing-up rings_], J. Algebra 74 (1982), 466–493.
]
