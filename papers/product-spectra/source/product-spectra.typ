#import "layout.typ": *
#set document(title: "Hausdorff dimensions for three uniform approximation exponents",
  author: "Daniel Campagnoli")
#show: layout
#set text(size: 12.35pt)
#set par(leading: .70em, spacing: .89em)
#let dimH = $op("dim")_"H"$
#let RR = $bb(R)$
#let QQ = $bb(Q)$
#let ZZ = $bb(Z)$
#let G = "https://arxiv.org/pdf/2507.03554"
#let Mo = "https://arxiv.org/pdf/2603.25071v1"
#let CD = "https://arxiv.org/pdf/1602.00314v1"
#let RRoy = "https://arxiv.org/pdf/1912.06483v1"
#let TW = "https://hexagonmath.org/pdf/2612.02311v1"
#let OA = "https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf"
#let OAcheck = "https://math.mit.edu/~drew/erh/"
#let Sch = "https://arxiv.org/pdf/2002.08228v5"
#let BM = "https://arxiv.org/pdf/1404.1889v3"
#let FMZ = "https://arxiv.org/pdf/2409.00521v1"
#let DF = "https://arxiv.org/pdf/1901.06602v13"
#let degree = math.op("deg")
#let part(name) = block(above: .9em, below: .55em)[#text(size: 13.1pt, weight: "bold", fill: blue)[#name]]
#let tbl(..cells) = block(above: .85em, below: .85em, width: 100%)[
  #set text(size: 11pt)
  #set par(leading: .47em, justify: false)
  #align(center)[#table(stroke: none, inset: (x: 8pt,y: 4.5pt),align: center+horizon,
           fill: (_,j)=>if j == 0 {rgb("#edf3f4")}, ..cells)]
]
#paper-title([Hausdorff dimensions for three \ uniform approximation exponents], author: [Daniel Campagnoli  #h(6pt)#text(size: 9pt)[#link("https://github.com/campers/ai-maths")[AI-generated mathematics, manuscript and Lean proofs]]])

#tag[Abstract.]We fix the irrationality exponent of a real number and prescribe how well it admits rational approximations at every sufficiently large scale. For a finite list of rational parameters the resulting Hausdorff dimension is algebraic. One or two conditions give a rational dimension. Three suffice to realise every positive algebraic degree, even with only the last value free. We also give a family indexed by an integer $N$ in which the degree grows on the scale of $log N$ for every sufficiently large $N$. The dimension tends to a rational limit. We determine the full interval of limit points of the rescaled error.

= 1. Uniform approximation and products

For irrational $xi$, let $mu(xi)$ be the supremum of the orders $w$ such that $abs(xi-p\/q)<q^(-w)$ for arbitrarily large integers $q$ and some integer $p$. For $x>=1$ let $f_(xi)(x)$ be the supremum of zero and all $a>0$ for which every sufficiently large real $X$ admits a reduced fraction $p\/q$ with
$
       1<=q<X, quad abs(xi-p/q)<=X^(-a) q^(-1-x). quad (1)
$
We prescribe $mu(xi)=1+W$ with $1<W<infinity$ and
$
 f_(xi)(x_i)=a_i, quad 1<=x_1<dots<x_m<W.
$
Write $E$ for this set of irrationals. All logarithms are natural.

#result([Theorem 1.])[There is a finite test for $E!=emptyset$ and, for nonempty $E$, a finite test for $dimH E>=d$. For nonempty $E$ and rational $W,x_i,a_i$, the dimension is algebraic, and rational if $m<=2$. For $m=3$, fix
$
 W=5/2, quad (x_1,x_2,x_3)=(1,2,9/4), quad (a_1,a_2)=(1/2,1/30).
$
For each integer $h>=1$ there is a nonempty open interval in which the positive rational values of $a_3$ giving $E!=emptyset$ and $dimH E$ of degree $h$ over $QQ$ are dense.]

#v(4pt)
The change at three comes from the time available after one prescribed value is reached. Two more requirements can force a long sequence of denominator increases before the next large approximation. The number of increases can be arbitrarily large while all three arguments in (1) remain fixed.

#pagebreak()
#part[Integer parameters in the product spectrum]

Write $W_r$ for the irrationals of exact exponent $r$, allowing $r=infinity$. For a fixed $xi$ and finite $r>=2$, let $b_(xi)(r)$ denote the largest $s>=r$ for which $xi$ is a product of elements of $W_r$ and $W_s$. The pointwise product criterion in \[2, Theorem 6\] gives
$
       b_(xi)(r)=r+r^2/(f_(xi)(r-1)), quad r^2/0=infinity. quad (2)
$
The maximum is attained. This supplies the link to Schleischitz’s #link(Sch+"#page=11")[Problem 5 \[10\]] on products. The dimension arguments below use only (1). In Theorem 1 the two fixed values in (2) are $b_(xi)(2)=10$ and $b_(xi)(3)=273$.

#result([Theorem 2.])[Let $d_N$ be the Hausdorff dimension under the conditions
$
 mu(xi)=7, quad b_(xi)(4)=68, quad b_(xi)(5)=2905, quad b_(xi)(6)=N.
$
Equivalently $W=6$ and
$
        f_(xi)(3)=1/4, quad f_(xi)(4)=1/116, quad f_(xi)(5)=36/(N-6).
$
These sets are nonempty for every real $N>=66822$. Their dimension increases strictly and satisfies
$
 D-d_N asymp N^(-gamma), quad D=65455/308473, quad
 gamma=(log rho)/(log ell), quad ell=414/95, quad rho=446120/142623.
$
For every integer $N>=66822$ the algebraic degree $e_N=[QQ(d_N):QQ]$ satisfies
$
       e_N asymp log N, quad limsup_(N->infinity) e_N/(log N)=2/(log ell).
$
Under the hypothesis on Dedekind zeta functions in #link(TW+"#page=2")[\[11, Theorem 1.2\]], the same quotient tends to $2\/log ell$ outside a set of natural density zero.]

The limit points of $N^gamma (D-d_N)$ form a closed interval with endpoints approximately $73.772292$ and $230.757275$. Section 9 gives the exact values.

The proof gives $n=log N\/log ell+O(1)$ with $e_N<=2n$. For each $n=2^k$, $k>=1$, Proposition 10 gives an explicit progression on which $e_N=2n$. Equality can fail elsewhere. For example,
$
                  d_152772=670397/3323309.
$
Only the density statement uses the recent uniform irreducibility estimate. We identify its analytic hypothesis and the separate source for it in §12.

#pagebreak()
#set text(size: 12pt)
#set par(leading: .66em, spacing: .86em)
#part[The first two transitions in $d_N$]

A long interval of slow growth of $d_N$ is followed by a much shorter interval in which the dimension rises to the next level. The shorter intervals are coloured in Figure 1. On the first, one additional denominator increase becomes necessary. Its size varies continuously until the next long interval begins. The same change occurs at each subsequent level.
#let samples = (
  (66822, 0.2017033333),
  (77673, 0.2017089029),
  (88525, 0.2017131059),
  (99377, 0.2017163902),
  (110229, 0.2017190272),
  (121081, 0.2017211912),
  (131933, 0.2017229990),
  (142784, 0.2017245316),
  (153636, 0.2017258477),
  (164488, 0.2017269901),
  (175340, 0.2017279910),
  (186192, 0.2017288751),
  (197044, 0.2017296865),
  (199521, 0.2023529359),
  (201999, 0.2029624951),
  (204477, 0.2035585795),
  (206955, 0.2041416378),
  (209433, 0.2047120991),
  (211911, 0.2052703731),
  (214389, 0.2058168521),
  (216867, 0.2063519114),
  (219345, 0.2068759105),
  (221823, 0.2073891935),
  (224301, 0.2078920906),
  (226779, 0.2083847331),
  (290207, 0.2083859077),
  (353635, 0.2083866607),
  (417063, 0.2083871846),
  (480491, 0.2083875701),
  (543919, 0.2083878657),
  (607348, 0.2083880995),
  (670776, 0.2083882891),
  (734204, 0.2083884460),
  (797632, 0.2083885779),
  (861060, 0.2083886903),
  (924488, 0.2083887873),
  (987917, 0.2083888773),
  (994682, 0.2086060664),
  (1001448, 0.2088208011),
  (1008214, 0.2090330929),
  (1014980, 0.2092429847),
  (1021745, 0.2094504879),
  (1028511, 0.2096557046),
  (1035277, 0.2098586439),
  (1042043, 0.2100593447),
  (1048808, 0.2102578159),
  (1055574, 0.2104541534),
  (1062340, 0.2106483639),
  (1069106, 0.2108404789),
  (1088347, 0.2108404872),
  (1107588, 0.2108404952),
  (1126829, 0.2108405029),
  (1146070, 0.2108405103),
  (1165311, 0.2108405175),
  (1184553, 0.2108405245),
  (1203794, 0.2108405313),
  (1223035, 0.2108405378),
  (1242276, 0.2108405441),
  (1261517, 0.2108405503),
  (1280758, 0.2108405562),
  (1300000, 0.2108405620),
)
#figure(
  block(width: 100%, height: 171pt)[
    #set text(size: 10.4pt,fill: muted)
    #let xx(n) = 46pt+397pt*calc.ln(n/66822)/calc.ln(1300000/66822)
    #let yy(y) = 145pt - 130pt*(y - .200)/.013
    #for (a,b) in ((197044,226779),(987917,1069106)){
      place(top+left,dx:xx(a),dy:15pt,rect(width:xx(b)-xx(a),height:130pt, fill:rgb("#dbeeed")))
    }
    #for y in (.200,.204,.208,.212){
      place(top+left,dx:46pt,dy:yy(y),line(length:397pt,stroke:.5pt+rule))
      place(top+left,dx:4pt,dy:yy(y)-3pt,[#if y==.200 [0.200] else [#y]])
    }
    #for (n,s) in ((100000,[100,000]),(200000,[200,000]),(500000,[500,000]),(1000000,[1,000,000])){
      place(top+left,dx:xx(n),dy:145pt,line(end:(0pt,4pt),stroke:.6pt+muted))
      place(top+left,dx:xx(n)-23pt,dy:153pt,block(width:46pt,align(center,s)))
    }
    #place(top+left,dx:46pt,dy:145pt,line(length:397pt,stroke:.6pt+muted))
    #place(top+left,dx:46pt,dy:15pt,line(end:(0pt,130pt),stroke:.6pt+muted))
    #place(top+left,dx:9pt,dy:-1pt,[$d_N$])
    #place(top+left,dx:440pt,dy:153pt,[$N$])
    #place(top+left,curve(
      curve.move((xx(samples.first().first()),yy(samples.first().last()))),
      ..samples.slice(1).map(v=>curve.line((xx(v.first()),yy(v.last())))),
      stroke:1.7pt+blue
    ))
  ],
  kind: image, supplement: [Figure],
  alt: "Increasing Hausdorff dimension with two short steep rises near 200 thousand and one million.",
  caption: [Hausdorff dimension in Theorem 2. The horizontal scale is logarithmic. The line joins 61 values calculated by the comparison in §9.],
)

#tag[Structure of the proof.]At the logarithm of each convergent denominator we record the best approximation so far, separately for each exponent. Keeping the records for the smallest argument retains all later arguments’ records as well. A covering count and a continued-fraction construction give the dimension formula in §3.

The cost of a jump depends on the preceding jumps. For two prescribed values the cheapest past fixes a single starting cost for the return, giving the rational formula in §4. For arbitrary finite lists, §§5–6 reduce the test at a proposed dimension to finitely many systems of inequalities.

In §§7–9 we solve the optimisation for two families of triples. The length of the return enters the power of a two-by-two matrix. Its two eigenvalues control both the convergence of the dimension and its algebraic degree. Sections 10–12 give the arithmetic arguments and the numerical checks.

#part[Related work]

Bugeaud and Liao #link(BM+"#page=3")[\[1, Theorem 1.2\]] prescribed an ordinary and a uniform exponent for approximation in a fixed base. For continued fractions, Fang, Moreira and Zhang #link(FMZ+"#page=13")[\[5, §1.3.3\]] studied lower bounds for the maximum of the first $n$ digits. In (1) the relevant scale is a denominator, and changing $x$ changes which earlier convergent gives the maximum. We count the surviving intervals directly. The general variational principle of Das, Fishman, Simmons and Urbański #link(DF+"#page=28")[\[4, Theorem 4.6\]] provides a comparison for exponents expressed in terms of successive minima.

#pagebreak()
= 2. Records among the convergents

Let $q_j$ be the denominators of the regular continued-fraction convergents of $xi$. Omit the initial denominators one. Write $u_j=log q_j$. Then
$
 W=limsup_j u_(j+1)/u_j, quad
 f_(xi)(x)=liminf_j ( max(0,max_(i<=j) (u_(i+1)-x u_i)) )/u_(j+1). quad (3)
$
Indeed any sufficiently late witness of positive order in (1) is a convergent by Legendre’s criterion. Its error lies between $1\/(2q_i q_(i+1))$ and $1\/(q_i q_(i+1))$. These bounds give the ordinary exponent by testing orders above two. In $q_j<X<=q_(j+1)$ the most demanding choice in (1) is $X=q_(j+1)$. Taking logarithms gives the second assertion up to an error at most $log 2\/u_(j+1)$. A finite initial segment contributes only $o(1)$.

At $x=1$, $1+f_(xi)(1)$ is the weak uniform exponent of German #link(G+"#page=2")[\[6, Definition 2\]]. The endpoint convention on $q$ is immaterial by replacing $X$ by $X\/2$ at an arbitrarily small loss of positive order. Compare Moshchevitin #link(Mo+"#page=2")[\[7, (7)–(9)\]] for the corresponding convergent formula and #link(Mo+"#page=4")[(16)] for the upper bound.

#part[Restrictions on the prescribed values]

Put $M_i=1-x_i\/W$. An admissible list necessarily satisfies
$
 0<=a_i<=M_i, quad a_j/M_j <= a_i/M_i, quad
 (1-a_j)/x_j <= (1-a_i)/x_i quad (i<j). quad (4)
$
For the cap, a late step of ratio $T=u_(k+1)\/u_k<=W+o(1)$ gives a score $u_(k+1)-x_i u_k$ at most $(M_i+o(1))u_(k+1)$. Moreover
$
       (T-x_j)_+/M_j <= (T-x_i)_+/M_i +o(1).
$
Take maxima and lower limits in (3). For the final inequality, a step attaining the maximum at $x_i$ at time $U=u_(k+1)$ has start at most $(1-a_i+o(1))U\/x_i$ since its end is at most $U$. At $x_j$ the same step loses at most $(x_j-x_i)$ times this start. This gives (4) if $a_i>0$. If $a_i=0$ the inequality is automatic.

The inequalities suffice for two prescribed values. Section 6 will give a line along which all pairs pass but the triple fails on infinitely many intervals.

#part[Nesting of strict record sequences]

A strict record at $x$ is a step $[u_j,u_(j+1)]$ whose score $u_(j+1)-x u_j$ exceeds zero and all earlier scores. Every strict record at $x_i$ is a strict record at $x_1$. Decreasing the argument gives the largest gain to the line with the latest start. We may therefore retain just the records at $x_1$ in all running maxima. When $a_1>0$ these records are infinite in number. Between them the maxima are constant. The smallest normalised maximum in such a gap occurs just before the next record.

#pagebreak()
= 3. A formula for the Hausdorff dimension

Suppose $a=a_1>0$ and put $x=x_1$. Use sequences
$
  1<T_j<=L_j, quad inf_j T_j>1, quad limsup_j T_j=W.
$
A step starts at logarithmic time $A_j$, jumps to $B_j=T_j A_j$ and next starts at $A_(j+1)=L_j A_j$. Set $S_1=F_(i,1)=0$ and
$
 S_(j+1)=(S_j+T_j-1)/L_j, quad
 F_(i,j+1)=max(F_(i,j),T_j-x_i)/L_j, quad
 d_j=(2-S_j)/(1+T_j). quad (5)
$
Thus $S_j=J_j\/A_j$ with $J_j=sum_(k<j)(B_k-A_k)$ the accumulated length of the jumps. We call $S_j$ the cost at this start. The $F_(i,j)$ are the normalised maxima before the jump.

#result([Lemma 3.])[The set $E$ is nonempty precisely when such a sequence exists with $liminf_j F_(i,j)=a_i$ for all $i$. In that case
$
                 dimH E=sup liminf_j d_j, quad (6)
$
over these sequences. For the upper bound it suffices to take the records of points in $E$.]

#tag[Proof.]Use the strict records at $x$ from §2. A finite initial segment has no effect on (5) in the limit. The current score supplies the next floor, so
$
   B_j-x A_j >= (a-o(1))A_(j+1), quad
   T_j >= lambda-o(1), quad lambda=x/(1-a)>1. quad (7)
$
Steps of ratio tending to $W$ eventually set records. Their scores divided by the start tend to $W-x>M_1$, whereas the earlier scores in these units are at most $M_1+o(1)$. Hence the retained ratios have upper limit $W$. Formula (3) gives the required lower limits in (5).

Work in a bounded real interval. Put the endpoints through step $j$ into bins of unit length. The first rational centre has $O(e^(2A_1))$ possibilities. At stage $k$ a centre confines the target to an interval of length $O(e^(-A_k-B_k))$. The next centres are within a comparable distance and are separated by $>> e^(-2A_(k+1))$. Since $A_(k+1)>=B_k$, each centre permits at most
$
                      O(e^(2A_(k+1)-A_k-B_k))
$
successors. Unit bins affect only the constant.

Thus one history through step $j$ costs at most
$
     exp(2A_j-J_j+O(j)) " intervals of length " O(e^(-A_j-B_j)). quad (8)
$
Fix bounds on the first start and on all ratios $T_j$ and a common lower bound above one for them, taking countable unions afterwards. With $A_j in [R,R+1)$ there are $O(log R)$ steps and $exp(O(log^2 R))$ histories. Every point has arbitrarily late indices with $d_j$ less than any strict upper bound for the right side of (6) restricted to actual records. In any still larger dimension the sum of the resulting cover costs over integral $R$ converges exponentially. This proves the upper bound.

#pagebreak()
#part[Realising a prescribed sequence]

We construct a compact subset of $E$ from any sequence in the lemma. Start in a continued-fraction cylinder inside any chosen open interval, with first log denominator $A_1$ large. Follow the planned logarithms $A_j,B_j$ using the following two kinds of choices.

#tag[At a jump.]Use any next digit in
$
                [e^(B_j-A_j), 2e^(B_j-A_j)).
$
The log denominator and log number of choices both increase by $B_j-A_j+O(1)$.

#tag[Between jumps.]Starting at planned time $p$ in the gap $[B_j,A_(j+1)]$, use a block of log length $t=sqrt(p)$ whenever it fits. Take all canonical finite continued fractions in $(0,1)$ with denominator in $[Q,2Q)$, $Q=ceil(e^t)$, and last digit at least two. Advance $p$ by $t$ and repeat. Omit the last unused piece of length less than $sqrt(p)$.

There are $asymp Q^2$ choices. For a lower bound pair denominators with numerators below $Q$. Removing pairs having a common divisor at least two costs at most
$
            Q^2 sum_(d>=2) d^(-2) + O(Q log Q),
$
and the series is less than one. The words are prefix-free because extending a word by a nonempty suffix ending in a digit at least two at least doubles the denominator. Concatenation multiplies denominators up to a factor two by the continuant identity. The increments of log denominator and log count are therefore $t+O(1)$ and $2t+O(1)$ respectively.

#part[Control of the rounding errors]

At each planned boundary $p$ the error in the actual log denominator is $O(sqrt(p))$. Each full block increases the square root of planned time by an amount bounded below, so there are $O(sqrt(p))$ blocks up to that time. The omitted remainders sum to $O(sqrt(p))$ since successive starts grow geometrically. These estimates also apply to the accumulated error in the logarithm of the number of choices.

Every digit within a gap has ratio $1+o(1)$ on the logarithmic scale. Its positive contribution to any normalised maximum is $o(1)$ since $x_i>=1$. The prescribed jumps have bounded ratios, so their actual ratios have upper limit $W$. At each new start the maxima obey the recurrence (5) with an additive error tending to zero. Since $inf_j L_j>1$, the propagated error tends to zero. Formula (3) places every infinite branch in $E$.

#pagebreak()
#part[Mass at intermediate scales]

Give equal conditional mass to all choices. Cylinders at planned scale $p$ have disjoint interiors and lengths $exp(-2p+O(sqrt(p)))$ by the length formula $1\/(q(q+q_"prev"))$. At $A=A_j$ the negative log mass of each cylinder is
$
                     U=2A-J_j+O(sqrt(A)).
$
At $B=B_j$ it is $U+B-A+O(sqrt(B))$. An interval of length $e^(-y)$ meets at most $O(1+exp(2p-y+O(sqrt(p))))$ cylinders at scale $p$. For $2A<=y<=2B$ use the better estimate from the two levels. The negative log mass of the interval is at least
$
            2A-J_j + max(0,y-A-B)-O(sqrt(A)).
$
After division by $y$ this is smallest, up to $o(1)$, at $A+B$, giving $d_j-o(1)$. For $2B<=y<=2A_(j+1)$ use a boundary within $O(sqrt(y))$ of $y\/2$ to get the bound $y-J_(j+1)-O(sqrt(y))$. Here the smallest ratio is at $2B$ up to $o(1)$. The mass distribution principle proves the reverse inequality in (6). #qed

#tag[Zero values.]If $a_1=0$, (4) forces all values to vanish. Take $T_j=W$, $L_j=W+j^2$ in the construction. Then $S_j$ and all $F_(i,j)$ tend to zero, giving dimension at least $2\/(1+W)$. For the upper bound use the $O(q)$ rationals of each denominator $q$ on a bounded interval and radii $q^(-v)$ for $v<1+W$. Their tails give dimension at most $2\/v$. Let $v$ increase to $1+W$.

#part[Accumulated length at successive records]

For later use, at the strict records in (7),
$
 S_(j+1)>=a(S_j+T_j-1)/(T_j-x)-o(1)
      >= a(S_j+W-1)/(W-x)-o(1). quad (9)
$
The quotient decreases with $T_j$ and $T_j-x$ stays away from zero. The last affine map has slope at most $1\/W<1$. Thus $liminf S_j>=h_*:=a(W-1)\/(W-x-a)$. Since some ratios tend to $W$, (6) gives
$
                     dimH E<=(2-h_*)/(1+W).
$
For a single prescribed value this is an equality. Take $T_j=W$, $L_j=(W-x)\/a$ throughout. The cost tends to $h_*$ and the normalised maximum tends to $a$.

#pagebreak()
= 4. Two prescribed values

Take $1<=x<y<W$, $a=f_(xi)(x)>0$, $b=f_(xi)(y)$ satisfying (4). Put $lambda=x\/(1-a)$ and for $T>x+a$ define
$
 h(T)=a(T-1)/(T-x-a), quad D_(0)(T)=(2-h(T))/(1+T), quad
 t=x+(a(y-x))/(a-b).
$
Then $max(lambda,y)<=t<=W$ by (4), and $lambda>x+a$. Put
$
 c_0=1, quad c_(j+1)=max((a c_j)/(W-x),(a c_j-b)/(y-x)), quad
 G=a+(x-1+a)sum_(j>=1)c_j.
$
The ratios $c_(j+1)\/c_j$ are nonincreasing. They start at $a\/(t-x)<=1\/lambda$ and stay above or equal to $a\/(W-x)$. Indeed after division by $c_j$ the second term decreases as $c_j$ decreases. The ratios are eventually constant, from the start if $b=0$. Comparison with the two geometric sums gives $h(W)<=G<=h(t)$. Since $h$ decreases strictly there is a unique $tau in [t,W]$ with $h(tau)=G$.

#result([Proposition 4.])[The pair occurs, and its Hausdorff dimension is
$
                      min(D_(0)(W),D_(0)(tau)). quad (10)
$
For rational data all quantities in (10) are rational.]

#tag[Upper bound.]The bound $D_(0)(W)$ follows from (9). Visit record starts $A_i$ where the normalised maximum at $y$ tends to $b$. For any fixed $j>=1$, (7) and the cap at the visit give
$
 (a-o(1))A_(i-j+1) <= B_(i-j)-x A_(i-j)
 <= min((W-x+o(1))A_(i-j), (b+o(1))A_i+(y-x)A_(i-j)).
$
Induction gives $A_(i-j)\/A_i>=c_j-o(1)$. The length of this earlier jump is at least $(x-1)A_(i-j)+(a-o(1))A_(i-j+1)$. Sum over any fixed number of earlier jumps, pass to the limit, then let their number tend to infinity. This yields $S_i>=G-o(1)$ along the visits.

For $D_(0)(tau)<D_(0)(W)$ assume a lower limit of the $d_j$ in (5) strictly greater than $D_(0)(tau)$. Fix $d'$ strictly between the two. At all sufficiently late starts $S_j<=2-d'(1+T_j)$. Whenever $S_j>=G-epsilon$ this forces $T_j<tau$ for small fixed $epsilon>0$.

The function $2-h(T)-D_(0)(tau)(1+T)$ is strictly concave for $T>x+a$, vanishes at $tau$ and is positive at $W$. Thus for $T_j<tau$ in this domain,
$
       h(T_j)-S_j >= (d'-D_(0)(tau))(1+T_j).
$
By (7) the ratios eventually stay away from $x+a$. The first inequality in (9) reads
$
 S_(j+1)>= S_j+(1-a/(T_j-x))(h(T_j)-S_j)-o(1).
$
The coefficient of the difference stays positive and bounded away from zero. Starting at a late visit this gives a fixed increase at every subsequent step, contradicting $S_j<=1$.

#pagebreak()
#part[The optimal two-value recurrence]

Take $L=(T-x)\/a$ with $t<=T<=W$. The latest step supplies exactly $a$ at $x$ and at least $b$ at $y$ at the next start. The cost obeys the affine contraction
$
         S mapsto a(S+T-1)/(T-x),
$
whose fixed point is $h(T)$. Use longer and longer runs at $W$, bringing $S$ to $h(W)+o(1)$.

Suppose $b>0$. After each run take the ratios
$
                    T_j^*=x+a c_(j-1)/c_j
$
in decreasing order of the indices $j>=1$, omitting the constant tail with value $W$. Thus the ratios descend to $t$. When $t=W$ this list is empty. Scale the final start to one. The preceding starts are $c_1,c_2,...$ through the long run, since the total multipliers are $c_(j-1)\/c_j$. The scores there at $y$ in the units of the final start are
$
                   a c_(j-1)-(y-x)c_j <= b.
$
The latest score is $b$ and older contributions before the run tend to zero. The cost at this visit is $G+o(1)$ by summing the lengths. If $b=0$ take a growing run of $t=y$ instead. The normalised maximum at $y$ decays to zero and the cost tends to $h(t)=G$.

From the visit return to $W$ by taking $T$ from $tau$ up to $W$ in steps of size tending to zero. The cost follows $h(T)$ with vanishing error, starting at $G=h(tau)$. Indeed one step contracts the error by at most $1\/lambda$, plus the change in $h$ between adjacent ratios.

On descent the fixed points increase, so each incoming cost is at most $h(T)+o(1)$. It is also at most $G+o(1)$ since the costs increase to the visiting cost up to vanishing error. For $T<=tau$ the latter gives rate at least $D_(0)(tau)-o(1)$. For $T in [tau,W]$ on either part, concavity of $2-h(T)-d(1+T)$ with $d$ given by (10) and the two endpoint tests suffice. Repeat with increasing accuracy and use Lemma 3. This proves (10). #qed

#tag[Example.]At $W=4$ take $(x,a)=(2,3\/7)$ and $(y,b)=(3,1\/6)$. Then $c_1=11\/42$ and all subsequent ratios are $3\/14$. Hence $G=19\/21$, $tau=26\/7$ and the dimension is $23\/99$. The individual requirements give dimensions $13\/55$ and $7\/25$. Thus the joint dimension is strictly smaller than both.

#pagebreak()
= 5. A finite criterion for prescribed exponents

Assume (4) and $a=a_1>0$. As before $x=x_1$, $lambda=x\/(1-a)$. For each positive requirement put
$
 c_i=a_i/M_i, quad lambda_i=x_i/(1-a_i), quad
 L_(i)(T)=(T-x_i)/a_i, quad h_(i)(T)=(T-1)/(L_(i)(T)-1),
$
defining $h_i$ for $T>x_i+a_i$ and optimising over $T>=lambda_i$. Over these indices put
$
 Lambda=max_i lambda_i, quad c_*=min_i c_i, quad
 L(T)=min_i L_(i)(T), quad H(T)=max_i h_(i)(T).
$
By (4), $L(T)>=T$ for $T>=Lambda$ and $H(W)=h_(1)(W)=h_*$. Let $z$ be the first argument with a zero value, or $W$ if there is none. Then $Lambda<=z<=W$.

#result([Proposition 5.])[For $d>=0$, the set $E$ is nonempty with $dimH E>=d$ if and only if both tests below pass.]

#tag[Endpoint inequalities.]Require
$
                 2-H(T)>=d(1+T) quad (T=z,W). quad (11)
$
Let $tau$ be the smallest $T in [Lambda,W]$ satisfying the inequality and set $K=2-d(1+tau)$. The full allowed interval is $[tau,W]$ by concavity of each $2-h_(i)(T)-d(1+T)$.

#tag[Jump constraints at each prescribed minimum.]For each $j$ with $a_j>0$, separately, take a time $0<r<=c_j$. Set all heights $V_i=r M_i$ and accumulated length $J=(h_*+W-1)r\/W$. Find disjoint ordered jumps $[p,b]$, allowing shared endpoints, inside $[r,1]$ followed by others inside $[1,Q]$ for $1<=Q<=1\/c_*$. At each jump require
$
      lambda p<=b<=W p, quad V_i>=a_i p quad (1<=i<=m),
      quad J+d(p+b)<=2p.
$
Then set $V_i<-max(V_i,b-x_i p)$ and $J<-J+b-p$. At time one, after jumps ending there and before any starting there, require $V_i>=a_i$ and $V_j=a_j$. At $Q$ require $V_i>=a_i Q$ and $J<=K Q$.

If the list before the visit is nonempty, impose the additional condition that its first jump ends at $b>=c_j$. Thus the two jump counts are bounded respectively by
$
      1+floor((log(1\/c_j))/(log lambda)), quad floor((log(1\/c_*))/(log lambda)).
$
Either list may be empty. At $d=0$ the first test and all cost conditions are automatic. One can then end at $Q=1$.

#pagebreak()
#part[Bound on the number of subsequent jumps]

#tag[Proof of necessity.]Take actual strict records of lower rate at least $d$. This suffices initially for $d<dimH E$ by Lemma 3, and for $d=0$ whenever $E$ is nonempty. For the first test use the one-value upper bound separately at every positive argument. If there is a zero argument $z$, use also (10) for each pair $x_i,z$. At a zero second value the return ratio in (10) is exactly $z$.

We need a start with cost at most $K+o(1)$ at or soon after a required visit. For $K>=1$ any start suffices. Otherwise $H(Lambda)=1$ gives $tau>Lambda$. There is a positive index $k$ with $h_(k)(tau)=K$ and
$
             2-h_(k)(T)<d(1+T) quad (lambda_k<=T<tau).
$
Indeed some left endpoint is $tau$. At every sufficiently late strict record for $x_k$, the cost at its start satisfies
$
                               S<=K+o(1). quad (12)
$
To prove this, take its ratio $T$. The next such record starts at relative time at most $(T-x_k)\/(a_k-o(1))$, since the current score must last that long. Any intervening jumps only add length. Consequently
$
 S_"next" >= S + (1-a_k/(T-x_k))(h_(k)(T)-S)-o(1).
$
Here $T>=lambda_k-o(1)$ and $lambda_k>x_k+a_k$. If $S>=K+delta$ for fixed $delta>0$, the rate bound forces $T<=tau-delta\/(2d)$ eventually. On this compact range $h_(k)(T)-S$ stays uniformly positive since $S<=2-d(1+T)+o(1)$. At each successive $x_k$ record the cost increases by a fixed positive amount. This is impossible and proves (12).

Now take starts tending to the prescribed minimum at $x_j$ and scale each to one. End there if $K>=1$. Otherwise stop at the first $x_k$ record starting at or after one. Its start is at most $M_k\/a_k+o(1)=1\/c_k+o(1)$ because the previous height at one is at most $M_k+o(1)$ and must last until this start. This gives the bound on $Q$.

Retain the first-argument records before time one with endpoint at least $c_j$ and all records from one up to the stopping start. Their number stays bounded by (7). Pass to a subsequence with fixed counts and convergent times, heights and costs. The limiting jumps satisfy the order and ratio bounds above.

#pagebreak()
#part[Truncation of the initial record sequence]

Write $p$ for the first retained start before time one, or one if there is none. Let $V_i^0$ be the limiting heights from the discarded prefix. Set $r=V_1^0\/M_1$. Then
$
             0<r<=min(p,c_j).
$
Indeed a discarded score comes from an endpoint at most $min(p,c_j)$, and $V_1^0>=a p$ with $p>=c_j\/W$. The line comparison of §2 gives $V_i^0<=r M_i$. Replacing the prefix by these larger heights preserves every floor. The height at the visit cannot rise above $a_j$ at $x_j$ since $r<=c_j$.

This replacement also respects the bound on $J$. A discarded record giving $V_1^0$ has limiting start $v>0$, ratio $T<=W$ and incoming cost at least $h_*$ by (9). Thus
$
 J_"old" >= (h_*+T-1)v
 >= (h_*+W-1)/(W-x) V_1^0 = (h_*+W-1)r/W.
$
The middle inequality follows by decreasing the quotient $(h_*+T-1)\/(T-x)$ to its value at $W$. No later cost increases. This proves the second test.

For equality take $d$ up to the dimension. Counts stay bounded uniformly and $r$ stays positive, since $r>=a c_j\/(W M_1)$. All inequalities are closed with bounded variables. A limit of the chosen $tau$ is admissible at equality. Using the least admissible $tau$ can only increase $K$.

#part[Concatenation of finite jump sequences]

#tag[Proof of sufficiency.]At $T in [tau,W]$ a step with total ratio $L(T)$ supplies every positive floor. Its cost map is $S mapsto (S+T-1)\/L(T)$ with fixed point $H(T)$. Start with a long run at $W$ and $L(W)=(W-x)\/a$. The cost tends to $h_*$.

Rescale a successful history so that $r\/W$ is the next start. The jump from $r\/W$ to $r$ gives heights $r M_i$ because earlier scores contribute at most $r M_i\/W$. The accumulated length at $r$ in these units is $(h_*+W-1)r\/W+o(1)$. The initial jump has rate $(2-h_*)\/(1+W)+o(1)$. Follow the chosen jumps. Heights are constant in each gap, so testing its right endpoint suffices. A positive height exactly at its floor at one cannot last through any further wait, so the continuation either starts there or is empty. All rates are at least $d-o(1)$ and the cost at the end is at most $K+o(1)$.

#pagebreak()
Repeat the step at $tau$. Since $H(tau)<=K$, this preserves the bound on cost and approaches $H(tau)$. Increase the ratio slowly from $tau$ to $W$ with total multiplier $L(T)$. The cost tracks $H(T)$ as in §4, since the contractions are uniform. All these steps satisfy the rate bound up to a vanishing error by the first test.

For zero values make a separate trip from a long run at $W$ to a long run at $z$, then slowly back to $W$. The starting cost $h_*+o(1)$ is at most $H(z)+o(1)$ and the maxima at the zero arguments decay geometrically during the run at $z$. Cycle through these trips and all positive requirements with increasing accuracy. The sequence has upper ratio limit $W$, every normalised maximum has the right lower limit and the lower limit of the rates is at least $d$. Lemma 3 completes the proof of Proposition 5. #qed

#part[Quantifier elimination and algebraicity]

At fixed input the numbers of variables and inequalities have a finite bound. For rational data one can obtain the jump bounds simply by multiplying by $lambda$ until the relevant product exceeds one. Each maximum in a history can be evaluated by splitting into its finitely many choices.

For variable $d$ we may use any admissible $tau<=z$, since the least one makes the last cost test easiest. Clearing positive denominators gives polynomial inequalities. Thus the set of admissible $d>=0$ is semialgebraic over the rationals for rational prescribed data, by elimination of real quantifiers. Its upper endpoint is a real algebraic number. This proves the first assertions of Theorem 1.

For a proposed rational $d>0$ one can even use rational linear programming. Check (11), then divide every time, height and length by $Q$. Now the final time is one and the visit time is variable in $[c_*,1]$. In each linear branch minimise the final cost $S$ before imposing $S<=K$. The feasible region is compact, by the lower bound on $r$ in the proof and the bounds on all the times. Set
$
                 T_0=min(W,(2-S)/d - 1).
$
Then $S<=K$ means precisely $T_0>=Lambda$ and $2-H(T_0)>=d(1+T_0)$. In fact these tests say $T_0>=tau$. Thus the comparison includes equality without computing any irrational left endpoint. The number of branches can be large.

#pagebreak()
= 6. Infinitely many gaps in a section of the spectrum

The bound on the length of a history in §5 depends on the prescribed values. This dependence is necessary even at three fixed arguments.

#result([Proposition 6.])[At $W=6$ take
$
       f_(xi)(1)=2/3, quad f_(xi)(3)=1/(2t), quad f_(xi)(4)=1/(3t), quad t>0.
$
Every pair occurs for $t>=5\/4$. The triple occurs exactly for
$
            t in {5/4} union union.big_(k>=1) [3^k,(13 dot 3^k-3)/8]. quad (13)
$
In particular the set of triples of possible values is not semialgebraic.]

#tag[Proof.]The three largest exponents in (2) are $8,4+32t,5+75t$. Put $c=1\/t$. Condition (4) is equivalent to $c<=4\/5$ and Proposition 4 settles each pair. Apply Proposition 5 with $d=0$ to the visit at the middle argument. A jump $[p,B]$ supplying the last value must satisfy
$
            B-3p<=c/2, quad B-4p>=c/3, quad B<=6p.
$
Thus $p=c\/6$ and $B=c$. This jump dominates every earlier score, so the history may start with it. If the initial jump already supplies the last value it too ends at $c$. The two larger arguments are now supplied until time one.

The first requirement allows the next start or terminal time anywhere in $[c,5c\/4]$. Every subsequent jump obeys $3p<=B<=3p+c\/2$. Discard jumps that fail to improve the first score. From $p$ the next start $s$ must satisfy
$
          B<=s<=(B-p)/(2\/3), quad "hence" quad 3p<=s<=3p+3c/4.
$
Conversely any such $s$ works with $B=p+2s\/3$. This gives $B<=6p$ since $p>=c$, and $B-4p<=c\/3$. The latest score suffices even if an earlier one is as large. Thus a start interval $[l,h]$ advances to $[3l,3h+3c\/4]$. After $k$ jumps the interval is
$
                   [c dot 3^k, c(13 dot 3^k-3)\/8].
$
It must contain one. All intermediate times are then automatically at most one. The same history visits both larger arguments. For the first argument an initial jump ending at $4\/5$ suffices. This proves (13). Parametrising by $c$ gives an affine line with infinitely many separated intervals, impossible for a semialgebraic set. #qed

#v(5pt)
Rivard-Cooke and Roy #link(RRoy+"#page=12")[\[9, Theorem 5.1\]] give an earlier nonsemialgebraic spectrum in parametric geometry of numbers. Their section has infinitely many isolated points. Formula (13) gives whole intervals in the present one-variable approximation problem.

#pagebreak()
= 7. Optimal jump sequences for three prescribed values

We now specialise to two families, denoted by I and II. In both write $x<y<z<W$ for the three arguments and $a,b,c$ for the corresponding values of $f_(xi)$. Only $c$ varies. We have $y=x+1=x\/(1-a)$. Put
$
 L_(x)(T)=(T-x)/a, quad h_(x)(T)=(T-1)/(L_(x)(T)-1)
$
and use the same notation for $y,z$. Define $g=b(W-z)\/(W-y)$.

#tbl(columns: 8,
  [Family], [$W$], [$x$], [$y$], [$z$], [$a$], [$b$], [$g$],
  [I], [$5\/2$], [1], [2], [$9\/4$], [$1\/2$], [$1\/30$], [$1\/60$],
  [II], [6], [3], [4], [5], [$1\/4$], [$1\/116$], [$1\/232$],
)

#part[The least cost at the second minimum]

Take long runs of the pair of ratios $(W,L_(x)(W))$, then the two indicated steps $(T,L_(x)(T))$. Write $sigma$ for the limiting cost at the start after the last step.

#tbl(columns: 6,
  [Family], [Repeat], [Step 1], [Step 2], [$h_*$], [$sigma$],
  [I], [$(5\/2,3)$], [$(13\/6,7\/3)$], [$(29\/14,15\/7)$], [$3\/4$], [$53\/60$],
  [II], [$(6,12)$], [$(25\/6,14\/3)$], [$(113\/28,29\/7)$], [$5\/11$], [$587\/638$],
)

At $x$ the normalised maximum is $a$ throughout in the limit. At $y$ it descends from $1\/6$ through $1\/14$ to $1\/30$ in I, and from $1\/6$ through $1\/28$ to $1\/116$ in II. At $z$ it decays to $g$. Substitution in (5) gives costs after step one of $23\/28$ and $239\/308$. The two descent rates are $15\/38,33\/86$ in I and $102\/341,377\/1551$ in II. Both exceed the corresponding repeated rate $(2-h_*)\/(1+W)$.

Conversely take a limiting visit to the minimum $b$ at $y$ along actual first-argument record starts. Scale the visiting time to one. The normalised maximum at $z$ is at most $g$ by the line comparison in §2. Write $p$ and $q'$ for the starts of the last and penultimate records. By (7) their scores at $x$ are at least $a$ and $a p$ in the limit. Their scores at $y$ are at most $b$. Hence $p>=a-b$ and $q'>=a p-b$. By (9) the visiting cost satisfies
$
                 S>=a+(x-1+a)p+(x-1+h_*)q'>=sigma.
$
The last inequality follows by inserting $(p,q')=(7\/15,1\/5)$ in I and $(7\/29,3\/58)$ in II. Thus the two displayed steps simultaneously minimise the cost and maximise the height available at $z$.

#pagebreak()
#part[Recurrence for the cost $s_j$]

Use a proposed rate $d>0$ with $(1+x)d<1$. From $s_0=sigma$ define
$
 t_j=(2-s_j)/d-1, quad ell_j=(t_j-x)/a, quad
 s_(j+1)=a+(s_j+x-1)/ell_j=Phi_(d)(s_j),
$
$
 Phi_(d)(s)=(a(1-d)(2-s))/(2-s-(1+x)d), quad
 P_n=product_(j=0)^(n-1)ell_j. quad (14)
$
Here $t_j$ is the largest ratio compatible with rate $d$ at cost $s_j$. The cost then drops to its smallest allowed value by waiting until the first requirement forces another jump. More precisely, consecutive limiting costs $w_i,w_(i+1)$ on a passage of lower rate at least $d$, with jump and total ratios $T_i,L_i$, satisfy
$
 L_i<=(T_i-x)/a, quad T_i<=(2-w_i)/d-1, quad
 w_(i+1)>=a+(w_i+x-1)/L_i >= Phi_(d)(w_i). quad (15)
$
The limiting costs $w_i$ lie in $[h_*,1]$ by (9), with $h_*>a$. The recursion (14) need not respect the upper bound $t_j<=W$. If the lower rate exceeds $d$ the second and last comparisons are strict.

Let $u$ solve $h_(x)(u)=sigma$, write $ell=L_(x)(u)$, and set
$
                 D=(2-sigma)/(1+u), quad d_-=(2-sigma)/(1+z).
$
The constants in II coincide with those in Theorem 2.

#tbl(columns: 5,
  [Family], [$u$], [$ell$], [$D$], [$(2-h_*)\/(1+W)$],
  [I], [$99\/46$], [$53\/23$], [$1541\/4350$], [$5\/14$],
  [II], [$777\/190$], [$414\/95$], [$65455\/308473$], [$17\/77$],
)

For $d in [d_-,D]$, $Phi_d$ is strictly increasing in $s$ on $[0,1]$ and strictly increasing in $d$ at positive $s$. The latter derivative has the sign of $s+x-1$. At $D$ the iterates are constant $s_j=sigma$, $t_j=u$. For $d<D$ the costs decrease strictly with $j$, remaining positive. The $t_j$ increase strictly with $j$ and decrease strictly with $d$.

At $d=d_-$ one already has $t_0=z$. Whenever $t_(j-1)=z$, (14) gives
$
 t_j=(2-a-a(1+x)\/(z-x))/d + (a(1+z))/(z-x)-1.
$
Substituting $D$ for $d$ gives $t_j-z>=801\/30820$ in I and $>=16781\/26182$ in II. Both exceed $1\/40$. Consequently for every $n>=1$ the ratio $t_n$ traverses $[z,z+1\/40]$ as $d$ decreases, with $t_(n-1)<z$ throughout.

#pagebreak()
#part[An exact dimension criterion]

Fix $n>=1$, $d in (d_-,D)$ with $z<t_n<=z+1\/40$. Put
$
 R=1+(t_n-1)/s_n, quad c=(t_n-z)/R, quad q=g/c. quad (16)
$
#result([Lemma 7.])[If $P_n<=q<=ell P_n$ and $q<R P_n$, then the prescribed set is nonempty with dimension exactly $d$.]

#tag[Construction.]For $T$ between the last ratio of the descent and $W$ we have $L_(x)(T)<=L_(y)(T)$, by direct substitution. The lower endpoint is below $u$. Since $s_n<1$ and $s_(n+1)<s_n$, we have $t_n<R<L_(x)(t_n)$. Also $c<=g$ and $L_(z)(W)>=L_(y)(W)>=L_(x)(W)$.

After the descent use the $n$ steps $(t_j,ell_j)$ for $0<=j<n$. They have rate $d$ and preserve the requirements at $x,y$. The old height at $z$ decays to $g\/P_n in [c,c R)$. The step $(t_n,R)$ now gives height exactly $c$ at $z$ and preserves both other floors. It fixes the cost at $s_n$.

Return slowly from $t_n$ to $W$ with total ratio $min(L_x,L_y,L_z)$ as in §5. Indeed at $t_n$ we have $h_(z)(t_n)=s_n=2-d(1+t_n)$ and $h_x,h_y$ are smaller since $R<L_(x)(t_n)<=L_(y)(t_n)$. At $W$ the maximum is $h_*$ with rate greater than $d$. Concavity supplies the inequalities between the endpoints. Repeating with increasing accuracy proves the lower bound.

#tag[Converse.]Assume a strictly larger lower rate. At late $z$ records the cost is at most $s_n+o(1)$ by the drift proof of (12), since $t_n-z=c R>c t_n$ and $2-h_(z)(T)-d(1+T)$ vanishes at $t_n$ and is positive at $W$. At a limiting visit to $b$ let $Q$ be the start of the first $z$ record at or after the visit. Then $Q<=q$ since the old height at $z$ is at most $g$. Thus only boundedly many first-argument jumps intervene. Pass to a subsequence with a fixed number $m$ of jumps and limiting ratios and costs.

We have $w_0>=sigma$, $w_m<=s_n$. The strict form of (15) and monotonicity of $Phi_d$ exclude $m<=n$. For $m>n$ work backwards from $w_m<=s_n$ to obtain $w_(m-j)<s_(n-j)$ for $1<=j<=n$.

From (15) the product of the $m$ multipliers satisfies
$
 Q>= (w_0+x-1)/(w_m-a) product_(i=1)^(m-1) (w_i+x-1)/(w_i-a)
 > (sigma+x-1)/(s_n-a) product_(i=0)^(n-1) (s_i+x-1)/(s_i-a)=ell P_n . quad (17)
$
Indeed each middle factor decreases with the cost and is greater than one, and $(sigma+x-1)\/(sigma-a)=ell$. This contradicts $Q<=q$. Lemma 3 proves the upper bound. #qed

#pagebreak()
= 8. Algebraic degrees at fixed $a_1$ and $a_2$

In I, (16) gives $R<3$ on the stated range by $s_n=2-d(1+t_n)$ and $d<D$. As $t_n$ goes from $z$ to $z+1\/40$, $c P_n$ goes continuously from zero to a value greater than $g=1\/60$, since $P_n>=2^n$. Choose an open interval of $d$ with $2g\/3<c P_n<g$. Then $P_n<q<3P_n\/2$ and Lemma 7 applies.

Set $Y=d\/(a(1-d))$. The cost recursion (14) is represented by
$
 vec(A_(j+1),B_(j+1)) = mat(-1,2;-1/a-Y,2/a-(x-1)Y)
             vec(A_j,B_j), quad (A_0,B_0)=(sigma,1).
$
Here and below a two-entry column denotes a vector. Then $s_j=A_j\/B_j$. Write $A=A_n$, $B=B_n$, $C=2B-A$. We have
$
   t_n+1=((1+a Y)C)/(a Y B), quad R=C/(a Y A),
   quad c=(A[(1+a Y) C-(1+z)a Y B])/(B C). quad (18)
$
The matrix has determinant $(1+x)Y$. At $Y=0$, $s_j=a$ for $j>=1$ with $B_j!=0$. Thus $A,B$ are coprime. No root of $C$ cancels since $C(0)!=0$. A root of $B$ could cancel only at $-1\/a$, where $B_n=((1+x)\/a)^n!=0$.

In I the components satisfy $V_(j+2)=3V_(j+1)-2Y V_j$. For $m>=0$ both $A_(2m)$ and $B_(2m)$ have degree $m$, with leading coefficients
$
             (-2)^m (sigma, e_m), quad e_m=1+3m sigma/2.
$
Indeed $A_(2m+1)=2B_(2m)-A_(2m)$ has degree $m$ with leading coefficient $(-2)^m (2e_m-sigma)$. The leading term of $B_(2m+1)$ is $(-2)^m (-sigma)Y^(m+1)$. The recurrence then gives the displayed even coefficients with $e_(m+1)=e_m+3sigma\/2$.

For even $n=2m$, the numerator of (18) has degree $n+1$ because $(1-z)e_m-sigma!=0$, while the denominator has degree $n$. For odd $n=2m+1$ the denominator has degree $n+1$ and the numerator no larger degree. In either case the rational map has degree $n+1$.

Write it as $U\/V$. Then $U(Y)-T V(Y)$ is irreducible over $QQ(T)$ by coprimality and linearity in $T$. Choose a rational $c_0$ in the interior of the image of the chosen interval in (16). This interior exists by continuity and nonconstancy. Substitute $T=c_0+1\/k$ over the rational function field. Hilbert irreducibility #link(CD+"#page=2")[\[3\]] gives arbitrarily large integer specialisations of $k$ preserving irreducibility and degree. The corresponding $Y$ and $d$ have degree $n+1$. Since $c_0$ can lie in any open subinterval of the image, these $c$ are dense there. For degree one use the images of rational $d$ in the original interval under the continuous map (18). #qed

#pagebreak()
= 9. Dimension formula for $b_(xi)(6)=N$

Use family II for every real $N>=66822$. Thus $c=36\/(N-6)$ and $q=g\/c=(N-6)\/8352>=8$. We determine $d_N$ by two formulas that agree at each transition.

For $d in [d_-,D]$ let $tau$ be the first $T>=5\/(1-c)$ with $2-h_(z)(T)>=d(1+T)$. Put
$
 K=h_(z)(tau)=2-d(1+tau), quad R=(tau-5)/c=1+(tau-1)/K.
$
We have $5\/(1-c)<tau<201\/40$. At the lower endpoint $h_z=1$ and $6d_->1$. At the upper endpoint $L_z>=8$ since $c<=1\/320$, so $h_z<0.58$. The inequality is also strict at six. Strict concavity gives the unique first crossing. It increases strictly with $d$ and $c$, so $K$ decreases strictly in both. As $7\/10<K<1$, we have
$
              tau<R<8<=L_(x)(tau)<L_(y)(tau).
$
At every late $z$ record the cost is at most $K+o(1)$ for lower rate at least $d$, by (12).

For each $n>=1$ there is a unique $delta_n=delta_(n)(c) in (d_-,D)$ with
$
          s_(n)(delta_n)=K(delta_n,c)
              quad "or equivalently" quad t_(n)(delta_n)=tau(delta_n,c).
$
Indeed $t_(n)(D)=u<5$ and $t_(n)(d_-)>=t_(1)(d_-)>201\/40$ by §7. The $delta_n$ increase strictly with $n$. Write $P_n=P_(n)(delta_n)$ for the product in (14) evaluated here.

#part[Bounds for the product $P_n$]

In II the ratios satisfy
$
        t_(j+1)=G_(d)(t_j), quad G_(d)(t)=7/(4d)-3/4-(1\/d-1)/(t-3).
$
At $D$ the two fixed points are $u=777\/190$ and $v=4415\/689$. For $t>=u$, $G_(d)(t)>=G_(D)(t)$ whenever $d<=D$. At $d=delta_n$ we have
$
 v-t_(j+1)<=(u-3)(v-t_j)/(t_j-3), quad
 ell^n<=P_n<=ell^n (v-u)/(v-201\/40)<2ell^n. quad (19)
$
The second comparison follows by multiplication, since $ell=4(u-3)$. Also $P_1<8$ because $t_0<5$ at $delta_1$. Choose the largest $n$ with $P_n<=q$. Thus $P_n<=q<P_(n+1)$.

#part[The two branches of $d_N$]

#result([Proposition 8.])[If $P_n<=q<=ell P_n$, then $d_N=delta_n$. If $ell P_n<q<P_(n+1)$, then $d_N$ is the unique $d in (delta_n,delta_(n+1))$ satisfying $B_(n)(d,c)=q$, where $B_n$ is given below.]

#pagebreak()
The first assertion is Lemma 7 since $R>5>ell$. To define $B_n$ take $d in [delta_n,delta_(n+1)]$ and work backwards from $u_(n+1)=K(d,c)$. Set
$
 u_i=Phi_d^(-1) (u_(i+1)) quad (i=n,...,1), quad u_0=sigma,
$
$
 B_(n)(d,c)=(sigma+2)/(K-a) product_(i=1)^n (u_i+2)/(u_i-a). quad (20)
$
At $delta_n$ the entries $u_1,...,u_(n+1)$ are $s_0,...,s_n$ evaluated at $delta_n$. At $delta_(n+1)$ they are $s_1,...,s_(n+1)$ at that point. The inverses exist and decrease continuously and strictly in $d$. Indeed the target of each inverse decreases while $Phi_d$ increases in both variables. At each intermediate $d$ its values at the two endpoint preimages straddle the desired output. Induct from $K$.

In particular $Phi_(d)(sigma)<=u_1<=sigma$ by comparison with the two endpoints. All $u_i>a$ and the factors in (20) increase with $d$. Using $(sigma+2)\/(sigma-a)=ell$ gives
$
               B_(n)(delta_n,c)=ell P_n, quad
               B_(n)(delta_(n+1),c)=P_(n+1).
$
Thus $P_(n+1)>ell P_n$ and the equation in the second case has a unique solution.

#tag[Jump sequence for the second branch.]After the same descent use $n+1$ jumps with total multipliers and jump ratios
$
 l_i=(u_i+2)/(u_(i+1)-a), quad T_i=3+a l_i quad (0<=i<=n).
$
Then $product_i l_i=B_n=q$. The incoming and outgoing costs at step $i$ are $u_i,u_(i+1)$. The bounds on $u_1$ give $u<=T_0<=t_(0)(d)$, hence the first rate is at least $d$. All subsequent steps have $T_i=(2-u_i)\/d-1$ and rate exactly $d$.

The ratios after the first increase since $Phi_(d)(u_1)<=Phi_(d)(sigma)<=u_1$ with at least one strict inequality. Strict decrease of the costs then propagates. The ratio following $T_n$ in (14) would be $tau$. As $G_d$ is increasing and $G_(d)(5)>201\/40$, this gives $T_n<5$. Thus all ratios are in $[u,5)$ and the third height decays to $g\/q=c$. Return through $(tau,R)$ and then to six exactly as in Lemma 7.

#pagebreak()
#tag[Upper bound.]Assume a strictly larger lower rate. As in Lemma 7 take a limiting visit at $y$ and continue to the first $z$ record at or after it. The costs satisfy $w_0>=sigma>K>=w_m$, excluding $m=0$. By the strict form of (15), $m<=n$ is impossible since $s_(n)(d)>=K$. If $m>=n+1$, working backwards gives $w_(m-j)<u_(n+1-j)$ for $1<=j<=n$. Consequently
$
 q>=Q>=(sigma+2)/(K-a)product_(i=1)^(m-1) (w_i+2)/(w_i-a)>B_(n)(d,c)=q,
$
a contradiction. This proves Proposition 8. #qed

#part[Monotonicity and the criterion $d_N>=d$]

As $N$ increases, $q$ increases and $c$ decreases. Each $delta_(n)(c)$ increases strictly since $K$ increases at fixed $d$. Thus $P_n$ decreases and each boundary occurs at most once. In a second interval the inverse costs at fixed $d$ increase and $B_n$ decreases. The solution therefore increases strictly. If the old $d$ is below the new $delta_n$ compare directly with this lower bound. Adjacent formulas agree at the endpoints and only finitely many boundaries occur on a bounded interval by (19). Thus $d_N$ is continuous and strictly increasing.

For $d_-<d<D$ find the first $m>=1$ with $s_(m)(d)<=K(d,c)$, up to $1+floor(log q\/log 4)$. If none exists reject $d_N>=d$ by (19) and $d_N<=delta_(n+1)$. For $m=1$ accept. For $m>1$ accept precisely if $B_(m-1)(d,c)<=q$. Indeed $delta_(m-1)<d<=delta_m$ and the two endpoint values of (20) give exactly this comparison. Section 10 expresses it by matrix powers and a single quadratic root.

#part[Asymptotic bounds for $D-d_N$]

Put $H_(0)(t)=(t-u)\/(v-t)$ and $rho=(v-3)\/(u-3)>1$. We have
$
      H_(0)(G_(D)(t))=rho H_(0)(t), quad
      H_(0)(t_n)>=rho^n H_(0)(t_0) quad (d=delta_n).
$
Indeed $G_d>=G_D$ on this orbit and $H_0$ increases there. The left side of the inequality stays bounded and $t_0-u=(2-sigma)(1\/d-1\/D)$. Thus $0<D-d=O(rho^(-n))$ uniformly.

#pagebreak()
Let $u_d<v_d$ be the fixed points of $G_d$ near $u,v$ for $d$ close to $D$. They are smooth since the fixed points are distinct. Write $rho_d=(v_d-3)\/(u_d-3)$. At $d=delta_n$ the same fractional linear identity is now exact,
$
 (t_n-u_d)/(v_d-t_n)=rho_d^n (t_0-u_d)/(v_d-t_0). quad (21)
$
The left side is bounded above and below away from zero since $5<t_n<201\/40$. Moreover $rho_d^n\/rho^n->1$ uniformly by the upper bound just proved. Since $abs(t_0-u_d)<<D-d$, we obtain $D-d asymp rho^(-n)$. This applies to both $delta_n$ and $delta_(n+1)$ with the same $c$. Now (19) and Proposition 8 give
$
  D-d_N asymp N^(-gamma), quad n=(log N)/(log ell)+O(1).
$

#part[Transition points between branches]

For $1<=lambda<=ell$ and $n>=2$ write $N_(n)(lambda)$ for the solution of $q=lambda P_n$. It is unique. At $N=66822$ we have $q=8<ell^n<=P_n$. As $N$ increases, $q$ tends to infinity while $P_n$ decreases continuously. Put $l_n=N_(n)(1)$ and $r_n=N_(n)(ell)$. The two intervals are $[l_n,r_n]$ and $(r_n,l_(n+1))$.

Fix $lambda$ and take $N=N_(n)(lambda)$, $d=d_N=delta_n$. Here $c asymp ell^(-n)$ by (19) and $t_n=tau=5+O(c)$. Denote the derivatives of $u_d,v_d$ at $D$ by $u',v'$. Differentiating the fixed point equation gives
$
 u'=((7\/4)(u-3)-1)/(D^2 (v-u))>0, quad v'= -7/(4D^2)-u'.
$
Set
$
 p=(2-sigma)/D^2, quad L_0=(v-u)/(v-5), quad kappa=((5-u)L_0)/(p+u').
$
Since $t_0-u_d=(p+u')(D-d)+O((D-d)^2)$ and $rho_d^n\/rho^n=1+O(n rho^(-n))$, substitution in (21) yields
$
               D-d=kappa rho^(-n)+O(n rho^(-2n)).
$
Here $c=o(rho^(-n))$ since $ell>rho$. Multiplying the identities
$
 (t_j-3)(v_d-t_(j+1))=(u_d-3)(v_d-t_j)
$
gives $P_(n)(v_d-tau)=[4(u_d-3)]^(n)(v_d-t_0)$. To retain the constant term in $N$, write $q(v_d-5)=lambda P_(n)(v_d-tau)+q(tau-5)$. As $q c=1\/232$ and $tau-5=c R$, this gives
$
 N_(n)(lambda)=6+8352 lambda [4(u_d-3)]^n (v_d-t_0)/(v_d-5)+(36R)/(v_d-5).
$

#pagebreak()
#part[Interval lengths and counts of integer parameters]

Put $beta=u' kappa\/(u-3)>0$ and $J=kappa((L_0-1)v'-p)\/(v-5)$. Using $(1+x)^n=1+n x+O(n^2 x^2)$ for $n abs(x)->0$, we obtain
$
 (4(u_d-3)/ell)^n=1-beta n rho^(-n)+O(n^2 rho^(-2n)), quad
 (v_d-t_0)/(v_d-5)=L_0+J rho^(-n)+O(n rho^(-2n)).
$
Since $ell<rho^2$ and $R->1+4\/(2-6D)$, it follows that
$
 N_(n)(lambda)=8352 lambda [L_0 ell^n+(ell\/rho)^(n)(J-L_0 beta n)]+Omega+o(1),
$
where $Omega=6+36(1+4\/(2-6D))\/(v-5)$ is independent of $lambda$. The first interval has length asymptotic to $8352 L_(0)(ell-1)ell^n$. For the second interval, subtraction at successive indices cancels $Omega$ and gives
$
 l_(n+1)-r_n=C(ell\/rho)^n (n+23402282949/9391107671)+o(1), quad
 C=8352 ell L_0 beta(1-1\/rho).
$
The fraction is $-1\/(rho-1)-J\/(L_0 beta)$. The number of integers strictly between $r_n$ and $l_(n+1)$ differs from the length by at most one.

Let $T(Y)$ count the integers up to $Y$ in the second intervals. For $l_n<=Y<l_(n+1)$, count just the preceding transition for a lower bound and sum through the current transition for an upper bound. Since $ell\/rho>1$ and $Y asymp ell^n$, this gives
$
       T(Y) asymp n(ell\/rho)^n asymp Y^(1-gamma) log Y.
$
Thus the second intervals have density zero although their lengths tend to infinity.

#result([Corollary.])[The set of subsequential limits of $F(N)=N^gamma (D-d_N)$ over integers $N$ is
$
           [M,rho M], quad M=kappa (8352 L_0)^gamma.
$
The endpoints are approximately $73.772292$ and $230.757275$.]

#tag[Proof.]Write $G(x)=D-d_x$. For $a<=x<=b$ monotonicity gives
$
                      a^gamma G(b)<= F(x)<= b^gamma G(a).
$
Take $[a,b]=[l_n,r_n]$ and then $[r_n,l_(n+1)]$. We have $l_n\/ell^n->8352L_0$ and $r_n\/ell^n->8352 ell L_0$. Also $rho^n G(l_n)$ and $rho^n G(r_n)$ both tend to $kappa$. Since $ell^gamma=rho$, the bounds tend to $M$ and $rho M$, respectively, on both intervals.

For each fixed $lambda in [1,ell]$ choose the integer
$
             m_n=min{floor(r_n),ceil(N_(n)(lambda))}.
$
Eventually $m_n in [l_n,r_n]$ and $abs(m_n-N_(n)(lambda))<=1$ since $r_n-l_n->infinity$. Discarding a finite prefix, the sequence increases strictly and $m_n\/ell^n->8352 lambda L_0$. Squeezing $G(m_n)$ between its endpoint values gives $F(m_n)->M lambda^gamma$. As $lambda$ varies, these limits fill the stated interval. #qed

#pagebreak()
= 10. Bounds on the algebraic degree of $d_N$

Assume $N$ integral. Use the two changes of variable
$
 X=d\/(1-d), quad Z=7-8X, quad
 L=mat(-1,2;(Z-15)\/2,Z+1), quad cal(D)=14-2Z=det L.
$
Both changes preserve degree. Write $H=232(sigma+2)=7452\/11$. The equality $tau-5=c R$ gives in both cases
$
       (1+X)K^2-(2-4X+c)K+2c=0. quad (22)
$
Indeed $(tau-5)K=c(1-d)(tau+1)$ and $tau+1=(2-K)\/d$. The root $K>7\/10$ is the larger one, since $c<=1\/320$.

In the first interval of Proposition 8 the matrix $L$ acts on the cost by the fractional linear transformation $Phi_d$ from (14). Thus at $d_N$ we have
$
          L^n vec(587,638) = vec(E,J\/2), quad K J=2E. quad (23)
$
Here $E,J$ denote polynomial entries. For the second interval put $M=L\/X$. In the notation of (20), for $i=1,...,n$,
$
       M vec(u_i,1)=l_i vec(u_(i+1),1), quad
       (1,-a)M^(-n) vec(K,1)=(sigma+2)/(B_(n)(d,c)).
$
The last equality uses $l_0=(sigma+2)\/(u_1-a)$ and holds throughout the interval of inversion. Since $M^(-1)=op("adj")(L)\/16$ and $B_n=q=1\/(232c)$ at $d_N$, here we set
$
 (4,-1) op("adj")(L)^n =(J\/2,4 dot 16^n H c-E), quad K J=2E. quad (24)
$
For either choice of $E,J$, eliminating $K$ gives the polynomial
$
 P(Z,c)=(15-Z)E^2-2(Z-3+2c)E J+4c J^2. quad (25)
$
Conversely, at any root with $Z!=15$ choose $K=2E\/J$ if $J!=0$. If $J=0$ then $E=0$ so either root of (22) works. This observation will let us bound the heights of roots that need not correspond to a valid construction.

#pagebreak()
#part[Coefficients of the two polynomials]

Set $U_0=0$, $U_1=1$ and $U_(i+1)=Z U_i-cal(D) U_(i-1)$. By the characteristic equation,
$
               L^n=U_n L-cal(D) U_(n-1) I
$
and likewise for its adjugate. In (23) we get
$
 E=689 U_n-587 cal(D) U_(n-1), quad
 J=(1863Z-7529)U_n-1276 cal(D) U_(n-1).
$
In (24) we get
$
 E=4 dot 16^n H c+7 U_n-cal(D) U_(n-1), quad
 J=(9Z-7) U_n-8 cal(D) U_(n-1).
$
For $n>=2$ the degrees of $E,J$ in $Z$ are $n-1,n$, with leading coefficients both equal to $g=1863$ or both equal to $g=9$. The leading term of (25) is $(4c-2)g^2 Z^(2n)$ and $c!=1\/2$. At $n=1$ substitution gives a nonzero polynomial of degree at most two in either case. This proves $e_N<=2n$.

#tag[No fixed root.]For fixed $Z in bb(C)$ there are at most two $c$ for each formula and each $n>=2$. It suffices to exclude a polynomial identity in $c$. If $J=0$ with $Z!=15$, $E$ cannot vanish identically. In (23) use invertibility for $Z!=7$ and evaluate at seven otherwise. In (24) use the nonzero coefficient of $c$. When $J!=0$ an identity would make
$
                 (Z-3+2c)^2-4c(15-Z)
$
a polynomial square in $c$ by completing the square in $E\/J$. Its discriminant in $c$ is $48(15-Z)(7-Z)$, forcing seven or fifteen. At seven $E(Z,0)\/J=1\/8$ in either formula, so $P(7,0)!=0$. At fifteen both $E(Z,0)$ and $J$ are positive since $cal(D)=-16$ and the recurrence has positive terms. Thus $P(15,0)!=0$ as well.

#part[Logarithmic height estimates]

Use the absolute logarithmic height $h(alpha)$. In a containing number field $K'$ of degree $b$ this is the sum of $log max(1,abs(alpha)_nu)$ over the places, weighted by the local degrees divided by $b$. Absolute values extend those of $QQ$. We use the product formula, in particular $h(1\/alpha)=h(alpha)$ for $alpha!=0$. Projective height uses the local maximum over all coordinates. A quadratic root has height at most the projective height of the coefficients plus $log 2$, by the local root bound after division by the leading coefficient.

#pagebreak()
#result([Lemma 9.])[All roots of (25) have bounded absolute height independently of $n,N$ in the two ranges.]

#tag[Proof.]Write $v=(587,638)^"t"$. Omit the finite set consisting of $7,15$, roots of $Z^2+8Z-56$ and roots of $det(v,L v)=0$. The latter determinant is a nonconstant linear polynomial. At any remaining root take $K$ as specified after (25). The distinct eigenvalues $lambda,nu$ of $L$ satisfy
$
    lambda+nu=Z, quad lambda nu=14-2Z, quad (lambda+2)(nu+2)=18.
$
Their heights and that of $K$ are $O(1+h(Z)+h(c))$ by the quadratic equations. Apply the spectral projections $(L-nu I)\/(lambda-nu)$ and $(L-lambda I)\/(nu-lambda)$ to the appropriate one of
$
      (1,-K)L^n v=0, quad (4,-1)op("adj")(L)^n vec(K,1)=4 dot 16^n H c.
$
The adjugate swaps the eigenvalues on the two spaces. Thus
$
        A lambda^n+B nu^n=R, quad h(A)+h(B)<<1+h(Z)+h(c).
$
The height estimate follows from the fixed number of field operations, using the local triangle inequality and product formula. At least one coefficient is nonzero. The second equation has nonzero right side and in the first $(1,-K)$ cannot annihilate both $v$ and $L v$. Label so $A!=0$.

At every place $w$ at least one of $abs(lambda)_w,abs(nu)_w$ is at most $a_w$, with $a_w=1$ at finite places and seven at infinite places, by the product 18 above. If $abs(lambda)_w>a_w$ solve for $lambda^n$. In either case
$
 max(1,abs(lambda)_w)^n <= 2^(epsilon_w) a_w^n
 max(1,abs(A^(-1))_w)max(1,abs(B)_w)max(1,abs(R)_w),
$
where $epsilon_w$ is one at infinite places and zero elsewhere. Since $h(R)=O(n+h(c))$, summation gives
$
             n h(lambda)<<n+h(Z)+h(c), quad h(Z)<=2h(lambda)+O(1).
$
The second bound follows from $Z=(lambda^2+14)\/(lambda+2)$ by taking the local maximum of numerator and denominator. Now $h(c)=O(n)$ by (19). Absorption gives $h(Z)=O(1)$ for large $n$, and bounded indices have only finitely many inputs. #qed

#part[Separation from a rational limit]

Lemma 9 gives $h(d_N-D)=O(1)$ since the change of variable and translation are fixed rational operations. At the chosen real embedding a nonzero algebraic number $beta$ of degree $e$ satisfies $-log abs(beta)<=e h(beta)$ by applying the definition to its reciprocal. Thus
$
 n log rho-O(1) <= -log(D-d_N) <= e_N h(d_N-D) << e_N.
$
Combined with $e_N<=2n$ this gives the two-sided degree estimate in Theorem 2.

#pagebreak()
= 11. Sharpness at powers of two

Suppose $n=2^k$ with $k>=1$. We show that $e_N=2n$ for $v_(2)(N-6) in {2,3,4}$, with at most a bounded number of exceptions per interval, uniformly in $n$. Here $v_2$ is the valuation at two normalised by $v_(2)(2)=1$. The condition selects seven classes modulo 32.

By Lemma 9 the roots of degree at most two in (25) form a fixed finite set over all these inputs. Indeed their conjugates have bounded height as well, so the rational coefficients of their monic minimal polynomials have bounded numerators and denominators. The no-fixed-root argument of §10 therefore gives only $O(1)$ integers in each interval with a factor of degree at most two. It remains to find a factor of degree at least $2n-2$.

#part[A root with prescribed valuation]

Extend the valuation to an algebraic closure. Give $Z$ weight $theta=n\/(2n-2)$, so the weight of $a Z^i$ is $v_(2)(a)+i theta$. The unique lowest term of $U_n$ is $Z^(n-1)$ of weight $n\/2$. Indeed, treating $cal(D)$ as a separate variable, the recurrence gives
$
 U_(2m)=U_m (2U_(m+1)-Z U_m), quad U_n equiv Z^(n-1) quad (mod 2).
$
For example the first identity follows by squaring $L^m$ and comparing the coefficient of $L$ before substituting $cal(D)=14-2Z$. Each term with $cal(D)$-exponent $1<=j<=n\/2-1$ therefore has weight after substitution at least
$
        1+j+(n-1-2j)theta=1+n/2-j/(n-1)>n/2.
$
In $cal(D)U_(n-1)$ the term with determinant exponent $j$ has weight at least $j+(n-2j)theta$. The minimum is at $j=n\/2$ with coefficient $plus.minus 1$ before substitution. This gives the unique lowest term $plus.minus 14^(n/2)$.

In either formula $E$ now has lowest terms at degrees zero and $n-1$, whereas $J$ has just one at degree $n-1$, all of weight $n\/2$. The extra term $4 dot 16^n H c$ in (24) has valuation at least $4n+2$. If $v_(2)(c)=0$ or $-1$, only the first summand of (25) contributes in weight $n$. At $v_(2)(c)=-2$ all three contribute, but the constant term survives and the coefficient at degree $2n-2$ is odd, being a sum of three odd units in this weight.

#pagebreak()
Thus $P(Z,c)$ has at least two lowest terms, at degrees zero and $2n-2$. Some root $Z$ has valuation $theta$. Otherwise every linear factor in the splitting field would have a unique lowest term, and so would the product. At this root $J!=0$ by its unique lowest term.

#part[Degree of the irreducible factor containing $Z$]

Since $theta$ has reduced denominator $n-1$, the elements $1,Z,...,Z^(n-2)$ have distinct valuations modulo one. Set $A=15-Z$, $B=Z-3+2c$ and $w=E\/J$. By (25),
$
                      A w^2-2B w+4c=0.
$
For $v_(2)(c)=-1$, the number $2c-3$ is even, so $v_(2)(B)>1\/2$. Thus $(A w-B)^2=B^2-4c A$ has valuation one. Multiplying the listed powers also by $A w-B$ gives $2(n-1)$ elements in $QQ(Z)$ with distinct valuations modulo one, since $n-1$ is odd. They are linearly independent over $QQ$.

For $v_(2)(c)=0$, take $Y=A w\/(2B)$. It satisfies $Y^2-Y+c A\/B^2=0$ with $A,B$ units. For $v_(2)(c)=-2$ take $Y=w$ and divide its equation by $A$. In either case the equation is monic integral and reduces to
$
                         Y^2+Y+1=0 quad "over" bb(F)_2.
$
Thus $Y$ is a unit with residue outside $bb(F)_2$. The $2(n-1)$ elements $Z^i,Y Z^i$, $0<=i<=n-2$, are again independent. At each index, divide a nonzero pair of rational coefficients by the smaller power of two in them. Reduction shows that the two terms cannot cancel to higher valuation. Different indices give distinct fractional valuations.

This gives a rational irreducible factor of degree at least $2n-2$. Outside the bounded exceptional set found above, there is no proper complementary factor. Consequently $P$ is irreducible and $e_N=2n$.

For instance, take $s$ consecutive integers in the window $2ell^n<q<=3ell^n$. By (19) all lie in the first interval. Every block of 32 meets all seven classes, so at least $7floor(s\/32)-B$ of the integers have degree $2n$, with $B$ independent of $k$ and $s$. Since these windows grow without bound, $n=log N\/log ell+O(1)$ and $e_N<=2n$, we obtain
$
                   limsup_(N->infinity) e_N/(log N)=2/(log ell).
$
This proof of sharpness uses no uniform form of Hilbert irreducibility.

#pagebreak()
#part[An arithmetic progression without exceptions]

#result([Proposition 10.])[Let $n=2^k$, $k>=1$, and let $N$ be an integer with
$
            2 ell^n < (N-6)/8352 <= 3ell^n.
$
If $N equiv 334 (mod 880)$, then $e_N=2n$. For $k$ outside the classes $4,7,10$ modulo 12, it suffices that $N equiv 14 (mod 80)$.]

#tag[Proof.]By (19), $P_n<2ell^n$ and $ell P_n>=ell^(n+1)>3ell^n$, so (23) applies. Put $t=N-6$. In both progressions $t equiv 8 (mod 16)$, hence we have a factor of degree at least $2n-2$. Clear denominators to obtain
$
 P_t=t[(15-Z)E^2-2(Z-3)E J]+144 J(J-E), quad
 vec(E,J)=M^n vec(587,1276),
$
where $M=mat(-1,1;Z-15,Z+1)$ is the matrix of (23) after doubling the second coordinate. If $P_t$ were reducible over $QQ$, the large irreducible factor would leave a factor of degree one or two. Gauss’s lemma gives such a factor over $ZZ$. The leading coefficient $(144-2t)1863^2$ is nonzero modulo five at $t equiv 3$ and modulo eleven at $t equiv 9$. Thus each reduction used below preserves both factor degrees.

To reproduce the two finite calculations, write $M^(2^k)=u_k M+v_k I$. Start at $(u_0,v_0)=(1,0)$ and square by
$
         (u,v) |-> (u(Z u+2v), v^2-(14-2Z)u^2).
$
Both progressions give $t equiv 3 (mod 5)$. Set $t=3$ and take the 25 elements $Z$ of $bb(F)_5[w]\/(w^2-2)$. For each, the pair at 16 equals the pair at 4. For $1<=k<=15$ the complete list of zeros of $P_t$ is
$
      (k,Z)=(4,2 plus.minus 2w), quad (7,plus.minus w), quad (10,3 plus.minus 2w).
$
This excludes linear factors throughout and quadratic factors except in the three indicated classes, since every quadratic splits in this field.

In the narrower progression we also have $t equiv 9 (mod 11)$. For each $a,b in bb(F)_11$ reduce modulo $Z^2-b Z-a$ and set $t=9$. The pair at 64 equals the pair at 4, and $P_t$ has nonzero remainder for all
$
  k=4+12i+3j, quad 0<=i<=4, quad 0<=j<=2.
$
The period 60 covers the three remaining classes. A quadratic divisor would have zero remainder in the test for its monic associate. This includes split and repeated factors. Thus $P_t$ is irreducible, and the change of variable in §10 gives $e_N=2n$. #qed

The interval contains every $N=334+880(ceil(19ell^n)+i)$ with integer $0<=i<=8ell^n$. At $n=2$ this gives 152 dimensions of degree four, from $N=318014$ to $N=450894$ in steps of 880.

The program `product_progression.py` checks the finite calculations by squaring $L$ in (23) directly. Modulo eleven, $Z=4$ is always a root. This explains why the calculation at five is still needed.

#pagebreak()
= 12. Algebraic degree of $d_N$ for almost all $N$

The following stronger estimate uses a separate input. Assume the Riemann hypothesis for Dedekind zeta functions of number fields, as in Tang, Wu and Xu #link(TW+"#page=2")[\[11, Theorem 1.2\]]. We obtain
$
   abs({N in ZZ : 66822<=N<=Y, e_N!=2n(N)}) << sqrt(Y)(log Y)^4. quad (26)
$
Here the braces count integers and $n(N)$ is the index selected by (19). This proves the remaining assertion of Theorem 2.

#part[Irreducibility over the parameter field]

Take $n>=2$. Both polynomials (25) are irreducible in $bb(C)(c)[Z]$. Neither has a factor depending only on $Z$, by the no-fixed-root calculation in §10. In case (23) the degree in $c$ is exactly one, which suffices.

In case (24) write
$
 (A,B)=(1,-1\/4)
       [1/16 mat(8-8X,-2;4+4X,-1)]^n.
$
Over $bb(C)(X)$ substitute $H c=A K+B$. This is an invertible affine change since $A!=0$. Up to a nonzero multiplier (25) becomes
$
 [H(1+X)-A]K^2 + [2A-B-H(2-4X)]K+2B.
$
Its discriminant is $R^2-24H X B$, where $R=2A+B-H(2-4X)$. The first power gives $A_1=(7-9X)\/16$, $B_1=-7\/64$. Multiplication by the matrix shows that for $n>=2$ the degrees of $A,B$ are $n,n-1$ and the leading coefficient of $A$ is four times that of $B$. Also
$
                 R(0)=7/4 (7/16)^n -2H<0.
$
If the discriminant were a rational function square it would be a polynomial square. Choose the sign of the square root to match the leading term of $R$. Since the difference of the squares has degree $n=degree R$, the root must be $R+k$ with $k$ a nonzero constant. At zero this gives $k=-2R(0)>0$. But the leading coefficient in $2k R+k^2=-24H X B$ gives $k=-3H\/2$. This contradiction and Gauss’s lemma prove both assertions.

#pagebreak()
#part[The uniform Hilbert estimate]

Substitute $c=36\/m$ with $m=N-6$ and clear denominators in (25). The resulting integral polynomial is irreducible in $QQ(m)[Z]$, of degree $2n$ in $Z$ and at most two in $m$. Its maximum absolute coefficient has logarithm $O(n)$, by the recurrence for $U_j$. Indeed the sum of the absolute coefficients grows at most by a factor 17 relative to the larger of the two preceding sums. The remaining formulas use a fixed number of products and factors at most exponential in $n$.

For an integral polynomial of total degree $d'$ and coefficient bound $H'$, irreducible over the rational function field, \[11\] bounds failures through $M$ positive integer parameters by
$
 O(sqrt(M)(d')^2 (2+d'+log(2H')+log(2M)) log(2M)).
$
This includes degree drops. The constant is absolute. At each index we need the hypothesis only for number fields of degree at most $2n+2$. This is a special case of the statement of #link(OA)[\[8, Theorem 1.1\]]. We make the dependence explicit so that the earlier results can be read independently of both recent papers.

Both intervals at index $n$ lie below $m<16704ell^(n+1)$ by (19). Thus the exception count there is $O(n^4 ell^(n/2))$. Summing up to $n<=log(Y\/8352)\/log ell$ and including the finite $n=1$ range proves (26). #qed

#part[Exact degrees for indices 1 through 5]

#result([Proposition 11.])[Unconditionally, $e_N=2n$ for all 93,812,981 integers in the table except $N=152772$, where $d_N=670397\/3323309$ and $e_N=1$.]

#tbl(columns: 5,
  [Index], [First $N$], [Second interval starts], [Last $N$], [Upper degree],
  [1], [66,822], [197,044], [226,778], [2],
  [2], [226,779], [987,917], [1,069,105], [4],
  [3], [1,069,106], [4,658,579], [4,837,053], [6],
  [4], [4,837,054], [21,078,834], [21,412,541], [8],
  [5], [21,412,542], [93,313,039], [93,879,802], [10],
)

For each boundary $q=lambda P_j$ of §9 with $lambda in {1,ell}$ write $c_N=36\/(N-6)$ and $q_N=(N-6)\/8352$. For consecutive integers $k,k+1$ use a rational $d$ satisfying
$
 delta_(j)(c_k)<d<delta_(j)(c_(k+1)), quad q_k<lambda P_(j)(d)<q_(k+1).
$
Since $P_(j)(d)$ decreases in $d$, the boundary lies strictly between these integers. The bounds on $d$ follow because $t_j-5-c_(N)(1+(t_j-1)\/s_j)$ has signs $-,+$ respectively at $d$. Its only zero is $delta_(j)(c_N)$. For $k=197043$ take $j=1$, $lambda=ell$ and $d=149729\/742226$. All ten witnesses are in `ExamplesTable.lean`.

For $n=1$ a rational root requires a square discriminant. Testing the square residues of the two discriminants leaves only $N=152772$ (`ExamplesSquares.lean`). Here (25) gives
$
  357747567232d^2-211842250217d+28176115513=0.
$
The roots are $670397\/3323309$ and $42029\/107648$. Only the first is below $D$.

#pagebreak()
#part[Certificates for degrees four to ten]

For $n>=2$ put $r=2n$ and $m=N-6$. Multiply (25) by $m$ for (23) and by $(11m)^2$ for (24). With $Z=7-8X$ the result is $8F(X)$ for $F in ZZ[X]$. Each certificate gives a prime $p equiv 1 mod r$ and $g in bb(F)_p$ with $zeta=g^((p-1)\/r)$ of order $r$. Modulo $p$, $F$ is nonzero. For $y^r=g$ the certificate gives $h in bb(F)_p[X]$ of degree below $r$ with nonzero linear coefficient and $F(h(y))=0$.

Frobenius sends $y$ to $zeta y$, so its orbit has size $r$. The values $h(zeta^i y)$ for $0<=i<r$ are also distinct. An equality would give a polynomial of degree below $r$ vanishing at $y$, with nonzero linear coefficient. An integral factor of $F$ vanishing modulo $p$ at $h(y)$ therefore has at least $r$ distinct roots and is nonzero modulo $p$. Gauss’s lemma gives irreducibility over $QQ$, hence $e_N=r$.

For example, $N=226779$ gives $F equiv 4X^4+2X^3+2X^2+3X+3 mod 5$. Take $y^4=2$ and $h(y)=3+y+2y^2$. This works for every $N equiv 4 mod 5$ in the same interval. The 39,147 classes cover all eight intervals, as verified in `SweepSummary.lean`. #qed

Two further calculations with reductions of unchanged degree use gcds with $X^(p^j)-X$ for $1<=j<=n$, or injectivity of Frobenius with a one-dimensional fixed space. Whether there are infinitely many degree drops remains open.

Lean also verifies Figure 1 at all 61 sample points, Theorem 1, the unconditional part of Theorem 2, the interval estimates and corollary in §9, Lemma 9, the seven classes and Proposition 10. For (26) the portable build assumes the uniform estimate in \[11\] and its zeta hypothesis. The joint build supplies both proofs in `ProductBoth.lean`.

#block[
#set text(size: 10.75pt)
#set par(leading: .55em, spacing: .63em, justify: false)
#tag[References]

#set par(hanging-indent: 1.54em)
\[1\] Y. Bugeaud and L. Liao. #link(BM)[_Uniform Diophantine approximation related to $b$-ary and $beta$-expansions._] arXiv:1404.1889v3 (2014).

\[2\] D. Campagnoli. _Products of numbers with prescribed irrationality exponents._ Companion manuscript, 29 December 2026, Theorem 6.

\[3\] A. Castillo and R. Dietmann. #link(CD)[_On Hilbert’s irreducibility theorem._] arXiv:1602.00314v1 (2016), Theorem 1 and Corollary 2.

\[4\] T. Das, L. Fishman, D. Simmons and M. Urbański. #link(DF)[_A variational principle in the parametric geometry of numbers._] arXiv:1901.06602v13 (2023).

\[5\] L. Fang, C. G. Moreira and Y. Zhang. #link(FMZ)[_Fractal geometry of continued fractions with large coefficients and dimension drop problems._] arXiv:2409.00521v1 (2024).

\[6\] O. N. German. #link(G)[_On the weak uniform Diophantine exponent of a real number._] arXiv:2507.03554v1 (2025).

\[7\] N. Moshchevitin. #link(Mo)[_Weak approximations, Diophantine exponents and two-dimensional lattices._] arXiv:2603.25071v1 (2026).

\[8\] OpenAI. #link(OA)[_The extended Riemann hypothesis for Dedekind zeta functions._] 11 December 2026. See also #link(OAcheck)[A. V. Sutherland’s verification record], 24 December 2026.

\[9\] M. Rivard-Cooke and D. Roy. #link(RRoy)[_Counter-examples in parametric geometry of numbers._] arXiv:1912.06483v1 (2019).

\[10\] J. Schleischitz. #link(Sch)[_Metric results on sumsets and Cartesian products of classes of Diophantine sets._] Results Math. 78 (2023), article 215. Numbering follows arXiv:2002.08228v5.

\[11\] Q. Tang, L. Wu and S. Xu. #link(TW)[_Uniform polynomial bounds for Hilbert irreducibility under GRH._] Hexagon 2612.02311v1, 15 December 2026.
]
#note[Daniel Campagnoli directed the project. AI agents developed the mathematics and wrote the paper and Lean proofs.]
