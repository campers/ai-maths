import RationalBracket

/-! Read one finite prescription per line. Fractions are exact. -/

open Sumsets.Spectra.Decide

def readRat (s : String) : Option ℚ := do
  match s.splitOn "/" with
  | [a] => return (← a.toInt? : ℤ)
  | [a,b] =>
    let d ← b.toNat?
    guard (d ≠ 0)
    return (← a.toInt? : ℤ) / (d : ℚ)
  | _ => none

def readPair (s : String) : Option (ℚ × ℚ) := do
  let [x,y] := s.splitOn "=" | none
  return (← readRat x, ← readRat y)

def ratio (q : ℚ) : String := s!"{q.num}/{q.den}"

def query (args : List String) : Option String := do
  let op :: v :: w :: rows := args | none
  let W ← readRat w
  guard (1 < W)
  let data ← rows.mapM readPair
  let I := data.map Prod.fst
  let a := fun x => (data.lookup x).getD 0
  guard (data.all fun (x,y) => decide (1 ≤ x ∧ x < W ∧ a x = y))
  match op with
  | "test" =>
    let d ← readRat v
    guard (0 ≤ d)
    return toString (answer W I a d)
  | "bounds" =>
    let n ← v.toNat?
    match bracket W I a n with
    | none => return "empty"
    | some (lo,hi) => return s!"[{ratio lo}, {ratio hi}]"
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let args := line.trimAscii.toString.splitOn " " |>.filter (· ≠ "")
    unless args.isEmpty do
      let some result := query args
        | throw <| IO.userError "Expected test d W or bounds n W, followed by consistent x=a pairs. Use integers or fractions, W>1, 1≤x<W, d≥0, n natural."
      stdout.putStrLn result
      stdout.flush
