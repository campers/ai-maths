#import "layout.typ": *
#set document(title: "Power sums in four variables", author: "Daniel Campagnoli", date: none)
#show: layout
#set page(margin: (x: 1.06in, top: .80in, bottom: .89in))
#set text(size: 12.5pt, hyphenate: false)
#set par(justify: false, leading: .63em, spacing: 1.04em)
#let css = "https://www.math.utah.edu/~singh/publications/conca_singh_soundararajan.pdf#page=11"
#let ku = "https://arxiv.org/pdf/1309.1098v2#page=26"
#let warm = rgb("#ac4724")
#let cross(two) = block(width: 152pt, height: 83pt, clip: true)[
  #let a = 29pt
  #let pos(x,y) = (76pt + a * x, 41.5pt - a * y)
  #let segment(x1,y1,x2,y2,hue) = place(top + left, line(start:pos(x1,y1),end:pos(x2,y2),stroke: (paint:hue,thickness:1.6pt,cap:"round")))
  #if two {
    segment(-1.19,-1.19,1.19,1.19,blue)
    segment(-1.19,1.19,1.19,-1.19,warm)
  } else {
    let steps = 198
    let xy(i) = {
      let t = -1.34+2.68*i/steps
      (t*t - 1, t*(t*t - 1))
    }
    for i in range(steps) {
      let (x,y) = xy(i)
      let (u,v) = xy(i+1)
      segment(x,y,u,v,blue)
    }
  }
  #place(top+left,dx:73.6pt,dy:39.1pt,circle(radius:2.4pt,fill:ink))
]
#text(size: 25.5pt, weight: "bold")[Power sums in four variables]
#v(2pt)
#text(size: 13.5pt)[Daniel Campagnoli  #h(6pt)#text(size: 9pt)[#link("https://github.com/campers/ai-maths")[AI-generated mathematics, manuscript and Lean proofs]]]
#v(4pt)
#line(length: 100%, stroke: .65pt + rule)
#v(3pt)

For an integer $b>2$, consider the complex solutions of
$
  x^2+y^2+z^2+w^2=0, quad x^b+y^b+z^b+w^b=0.
$
Exclude the all-zero solution and count proportional solutions as one point. The points form a curve.

The curve splits into two or more components exactly when $b$ is 5, 8 or any integer that leaves a remainder of 2 on division by 4 (6, 10, 14, 18, …).

The curves for $b=5$ and $b=11$ have the same eight crossing points.

#block(width:100%, fill:rgb("#f2f6f5"), above:8pt, below:5pt, inset:(top:4pt,bottom:10pt))[
 #set par(leading:4pt)
 #grid(columns: (1fr,1fr), row-gutter:2pt, align:center,
   cross(true), cross(false),
   text(size:11.7pt)[*$b=5$* #h(4pt) Two curves meet],
   text(size:11.7pt)[*$b=11$* #h(4pt) One curve crosses itself])
]
#text(size:10.5pt,fill:muted)[Each sketch shows one crossing. The curves lie in complex projective space.]

For $b=5,11,17,23,…$, all eight crossings lie in the plane $x+y+z+w=0$. If one of these curves splits, a component of least degree $r$ must meet the others at more than $r$ of those crossings. A curve of degree $r$ can meet a plane that often only if it lies entirely in the plane.

The plane and the first equation define a conic. At $b=5$ the entire conic lies on the curve. For every larger exponent in this sequence, neither branch at a crossing shares the conic’s tangent. That rules out the conic as a component, so the curve cannot split.

#link(css)[Conca, Singh and Soundararajan] predicted exactly which curves have singular points and still form a single component. In November 2026, #link(ku)[Neeraj Kumar] reduced their conjecture to the cases $b=11,17,23,29,…$

Lean verified the criteria in §§13–14 for every $b>2$ and the answer to #link("https://arxiv.org/pdf/1309.1098v2#page=30")[Kumar’s question about three equations]. Section 3 of the paper explains why the primality test determines whether the curve splits.

#line(length: 100%, stroke: .55pt + rule)
#note[Daniel Campagnoli directed the project. AI agents developed the arguments and wrote the paper and code.]
