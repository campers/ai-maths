import SpectrumSolve

/-! A line-oriented interface to the proved rational calculation. -/

open Sumsets.Spectra.Duo

def readRat (s : String) : Option ℚ := do
  match s.splitOn "/" with
  | [a] => return (← a.toInt? : ℤ)
  | [a,b] =>
    let d ← b.toNat?
    guard (d ≠ 0)
    return (← a.toInt? : ℤ) / (d : ℚ)
  | _ => none

def display (args : List String) : IO Unit := do
  match args.mapM readRat with
  | some [w,x,y,a,b] =>
    match solve w x y a b with
    | some d => IO.println s!"{d.num}/{d.den}"
    | none => IO.println "none"
  | _ => throw <| IO.userError "Expected W x y a b as integers or fractions with positive denominator"

def main (args : List String) : IO Unit := do
  if !args.isEmpty then display args
  else
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      display (line.trimAscii.toString.splitOn " " |>.filter (· ≠ ""))
