module

public import SpectrumTailIdentity

/-! One identity transports the full trajectory from index zero or the transition from index one. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d θ c : ℝ} {n k : ℕ}

open Polynomial

variable {F : Type*} [Field F] [CharZero F]

/-- Test the vector after m steps against the normalised terminal cost. -/
@[expose] def form (a b : ℚ) (z s : F) (m : ℕ) :=
  aeval z (J a b m) * s - 2*aeval z (G a b m)

theorem form_zero (a b : ℚ) (z s : F) : form a b z s 0 = b*s-2*a := by
  simp [form,J,G,column]

theorem form_succ (a b : ℚ) (z s : F) (m : ℕ) :
    form a b z s (m+1) =
    ((z-15)*aeval z (G a b m)+(z+1)*aeval z (J a b m))*s -
      2*(aeval z (J a b m)-aeval z (G a b m)) := by
  simp [form,J_next,G_next]

variable (H : Drive second d c θ n)
include H

theorem transport (a b : ℚ) (hf : 0 < k ∨ θ = 1) (m : ℕ) :
    second.Q d θ (k+m) * form a b (variableZ d) (second.S d θ (k+m)) m =
    16^m * (second.Q d θ k * ((b:ℝ)*second.S d θ k-2*a)) := by
  induction m with
  | zero => rw [Nat.add_zero,form_zero,pow_zero,one_mul]
  | succ m ih =>
    have hh : 0 < k+m ∨ θ = 1 := hf.imp_left (by omega)
    rw [Nat.add_succ,Q,form_succ,mul_assoc,step_identity H hh,pow_succ',mul_left_comm,
      ← form,ih,mul_assoc]

theorem regular (he : θ = 1) :
    form 587 1276 (variableZ d) (second.S d θ n) n = 0 := by
  have h := transport H 587 1276 (k:=0) (Or.inr he) n
  rw [Nat.zero_add] at h
  apply mul_left_cancel₀ (H.pp n).ne'
  rw [h,S]
  change 16^n * (second.Q d θ 0 * (((1276:ℚ):ℝ)*(587/638)-2*((587:ℚ):ℝ))) = _
  norm_num

theorem shifted {w : ℚ} {m : ℕ} (hw : c = w) (hn : n = m+1) (he : θ ≠ 1) :
    form 1 8 (variableZ d) (second.S d θ n) m = 2*(shift w m:ℝ) := by
  have h := transport H 1 8 (k:=1) (by exact Or.inl one_pos) m
  rw [Nat.add_comm,← hn] at h
  have ht : second.Q d θ n = second.g/c := by
    have hh := H.stop
    rw [Family.factor,ite_eq_right he,one_mul] at hh
    exact le_antisymm H.start hh
  have hq : second.Q d θ n * (w:ℝ) = 1/232 := by
    rw [← hw,ht,div_mul_cancel₀ _ H.cp.ne']; rfl
  have ha := H.save 0
  change (second.S d θ 1-1/4)*second.len (second.T d θ 0) = 587/638+3-1 at ha
  apply mul_left_cancel₀ (H.pp n).ne'
  rw [h,shift,Q,Q]
  push_cast
  linarith only [congrArg (fun x => 16^m*x) hq,congrArg (fun x => 16^m*x) ha]

end Sumsets.Spectra.IntegerFamily
