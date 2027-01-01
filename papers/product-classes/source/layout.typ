#let ink = rgb("#192732")
#let blue = rgb("#115a64")
#let muted = rgb("#425864")
#let rule = rgb("#b8cbd1")
#let layout(body) = {
  set page(
    paper: "us-letter",
    margin: (x: 1.06in, top: .96in, bottom: .94in),
    header-ascent: 21pt,
    header: context if counter(page).get().first() > 1 [
      #set text(font: "Libertinus Serif", size: 9.3pt, fill: muted)
      #text(fill: ink, weight: "semibold")[Exact irrationality exponents]
      #h(1fr)Products of exact irrationality classes
      #v(4pt)
      #line(length: 100%, stroke: .5pt + rule)
    ],
    footer-descent: 19.6pt,
    footer: context [
      #set text(font: "Libertinus Serif", size: 9.3pt, fill: muted)
      #line(length: 100%, stroke: .5pt + rule)
      #v(6pt)
      29 December 2026 #h(1fr) #text(fill: ink)[#counter(page).display("1 / 1", both: true)]
    ],
  )
  set text(font: "Libertinus Serif", size: 11.6pt, fill: ink, lang: "en")
  set par(leading: .60em, spacing: .86em, justify: true)
  set math.equation(numbering: none)
  show math.equation: set text(font: "New Computer Modern Math", size: 1em)
  show math.equation.where(block: true): set block(above: .7em, below: .7em, breakable: false)
  show link: set text(fill: blue)
  show heading.where(level: 1): it => block(above: 1.1em, below: .95em, width: 100%)[
    #text(size: 17pt, weight: "semibold", fill: ink)[#it.body]
  ]
  show heading.where(level: 2): it => block(above: 1.0em, below: .6em)[
    #text(size: 12.5pt, weight: "bold", fill: ink)[#it.body]
  ]
  body
}
#let paper-title(title, author: none) = {
  set par(justify: false)
  block(width: 100%)[
    #set par(leading: 6pt, justify: false)
    #text(size: 26.3pt, weight: "bold", hyphenate: false)[#title]
  ]
  if author != none {
    v(3pt)
    text(size: 13.3pt)[#author]
  }
  v(6pt)
  line(length: 100%, stroke: .6pt + rule)
  v(3pt)
}
#let tag(name) = text(fill: ink, weight: "bold")[#name#h(.35em)]
#let result(label, body) = block(width: 100%, above: 10pt, below: 11pt)[
  #tag(label)#body
]
#let note(body) = block(width: 100%, above: 9pt, below: 7pt)[
  #set par(leading: .55em, justify: false)
  #text(size: 10.25pt, fill: muted)[#body]
]
#let qed = box(width: 6pt, height: 6pt, fill: blue, baseline: 0pt)
