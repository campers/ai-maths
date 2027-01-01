import RationalBracket

open Sumsets.Spectra.Decide

def trial (label : String) (expected : Bool) (test : Unit → Bool) : IO Unit := do
  let out ← IO.getStdout
  let start ← IO.monoMsNow
  let b := test ()
  let stop ← IO.monoMsNow
  out.putStrLn s!"{label} {b} {stop-start} ms"
  out.flush
  if b != expected then throw (IO.userError label)

def main : IO Unit := do
  trial "empty" true fun _ => answer 2 [] (fun _ => 42) (2/3)
  trial "one" true fun _ => answer 2 [1] (fun _ => 1/2) (1/3)
  trial "above" false fun _ => answer 2 [1] (fun _ => 1/2) (1/3+1/10^20)
  trial "one interior" true fun _ => answer 3 [1] (fun _ => 1/3) (2/5)
  trial "unsorted repeat" true fun _ => answer 4 [3,1,2,3] (fun i => (4-i)/8) (2/7)
  trial "positive triple" true fun _ => answer 4 [1,2,3] (fun i => (4-i)/8) (2/7+1/10^20)
  trial "two different cuts" true fun _ => answer 4 [1,2] (fun i => (3-i)/4) 0
  trial "positive target" true fun _ => answer 4 [1,2] (fun i => (3-i)/4) (1/4)
  trial "triple equality" true fun _ => answer 4 [1,2,3] (fun i => (4-i)/8) (11/35)
  trial "triple above" false fun _ => answer 4 [1,2,3] (fun i => (4-i)/8) (11/35+1/10^30)
  trial "pair equality" true fun _ => answer 4 [1,2] (fun i => (3-i)/4) (7/25)
  trial "pair above" false fun _ => answer 4 [1,2] (fun i => (3-i)/4) (7/25+1/10^30)
  let gap (i : ℚ) : ℚ := if i = 1 then 1/2 else 1/10
  trial "gap nonempty" true fun _ => answer 4 [1,2] gap 0
  trial "gap positive" true fun _ => answer 4 [1,2] gap (1/4)
  trial "all zero" true fun _ => answer 3 [2,1] (fun _ => 0) (1/2)
  trial "zero after positive" true fun _ => answer 4 [2,1] (fun i => if i=1 then 1/2 else 0) 0
  trial "incompatible" false fun _ => answer 3 [1,2] (fun i => if i=1 then 0 else 1/10) 0
  trial "over cap" false fun _ => answer 2 [1] (fun _ => 3/4) 0
  trial "bracket one" true fun _ =>
    bracket 2 [1] (fun _ => 1/2) 10 == some (341/1024,342/1024)
  trial "bracket pair" true fun _ =>
    bracket 4 [1,2] (fun i => (3-i)/4) 12 == some (1146/4096,1147/4096)
  trial "bracket triple" true fun _ =>
    bracket 4 [1,2,3] (fun i => (4-i)/8) 10 == some (321/1024,322/1024)
  trial "bracket empty set" true fun _ =>
    bracket 3 [1,2] (fun i => if i=1 then 0 else 1/10) 10 == none
  let triple (i : ℚ) : ℚ := if i = 1 then 1/2 else if i = 2 then 1/30 else 11/2000
  trial "quadratic lower" true fun _ => answer (5/2) [1,2,9/4] triple (34782/100000)
  trial "quadratic upper" false fun _ => answer (5/2) [1,2,9/4] triple (34783/100000)
