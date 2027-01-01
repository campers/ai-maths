module

public import SweepWrap

/-! The polynomials represented by the code of a root and by a list of coefficient triples. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Polynomial

noncomputable section

@[expose] def unpack (code : ℕ) : ℕ → ℕ[X]
  | 0 => 0
  | d+1 => C (code%65536) + X*unpack (code/65536) d

@[expose] def small (p t : ℕ) : List Triple → ℕ[X]
  | [] => 0
  | a::l => C (reduced p t a) + X*small p t l

@[expose] def integral (t : ℕ) : List Triple → ℤ[X]
  | [] => 0
  | a::l => C (a.1 + (a.2.1 + a.2.2 * (t:ℤ)) * t) + X*integral t l

variable {d p t code : ℕ} {l : List Triple}

theorem unpack_eval (code d : ℕ) : (unpack code d).eval radix = packed code d := by
  induction d generalizing code with
  | zero => simp [packed,unpack]
  | succ d ih => simp only [unpack,packed,eval_add,eval_C,eval_mul,eval_X,ih]

theorem unpack_coeff (hd : 2 ≤ d) :
    (unpack code d).coeff 1 = code/65536%65536 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 2]
  simp [unpack,coeff_X_mul]

theorem unpack_size (code d : ℕ) :
    (unpack code d).eval 1 ≤ d * 65536 := by
  induction d generalizing code with
  | zero => simp [unpack]
  | succ d ih =>
    rw [unpack,eval_add,eval_mul,eval_C,eval_X,one_mul]
    have := Nat.mod_lt code (by decide : 0 < 65536)
    have := ih (code/65536)
    omega

theorem unpack_degree (code d : ℕ) :
    (unpack code d).natDegree ≤ d-1 := by
  induction d generalizing code with
  | zero => simp [unpack]
  | succ d ih =>
    cases d with
    | zero => simp [unpack]
    | succ n =>
      rw [unpack]
      apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X]
        have := ih (code/65536)
        omega

theorem small_eval (p t x : ℕ) (l : List Triple) : (small p t l).eval x = atBase p t x l := by
  induction l with
  | nil => simp [small,atBase]
  | cons a l ih => simp only [small,atBase,eval_add,eval_C,eval_mul,eval_X,ih]

theorem reduced_lt (hp : 0 < p) (t : ℕ) (a : Triple) : reduced p t a < p := by
  have h : (0:ℤ) < p := by omega
  unfold reduced
  have := Int.emod_lt_of_pos (a.1+(a.2.1+a.2.2*(t:ℤ))*t) h
  omega

theorem small_size (hp : 0 < p) (t : ℕ) (l : List Triple) :
    (small p t l).eval 1 ≤ l.length*p := by
  induction l with
  | nil => simp [small]
  | cons a l ih =>
    rw [small,eval_add,eval_mul,eval_C,eval_X,one_mul,List.length_cons,Nat.succ_mul]
    have := reduced_lt hp t a
    omega

theorem small_degree (p t : ℕ) (l : List Triple) :
    (small p t l).natDegree ≤ l.length-1 := by
  induction l with
  | nil => simp [small]
  | cons a l ih =>
    cases l with
    | nil => simp [small]
    | cons b l =>
      rw [small]
      refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      simp only [natDegree_X,List.length_cons] at ih ⊢
      omega

theorem small_zero (hp : 0 < p) (t : ℕ) (l : List Triple) : atBase p t 0 l < p := by
  cases l with
  | nil => exact hp
  | cons a l => simpa only [atBase,zero_mul,add_zero] using reduced_lt hp t a

end

end Sumsets.Spectra.IntegerFamily.Certificates
