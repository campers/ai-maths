module

public import SieveKernel
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Sieve
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Reindex the multiples including the right endpoint and excluding the left. -/
theorem dyadic_multiples {M : Type*} [AddCommMonoid M] (P : ℕ) {d : ℕ} (hd : 0 < d)
    (f : ℕ → M) :
    (∑ n ∈ Ioc P (2*P), if d ∣ n then f n else 0) =
    ∑ u ∈ Ioc (P/d) (2*P/d), f (d*u) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun u _ => d*u)
  · intro u hu
    obtain ⟨hp, hq⟩ := mem_Ioc.mp hu
    rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm u] at hp
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm u] at hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,hq⟩, dvd_mul_right _ _⟩
  · intro u _ w _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    obtain ⟨h, u, rfl⟩ := mem_filter.mp hn
    obtain ⟨hp, hq⟩ := mem_Ioc.mp h
    rw [Nat.mul_comm] at hp
    refine ⟨u, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr hp, ?_⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
    exact hq
  · intros
    rfl

theorem floor_error (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (↑(n/d : ℕ) : ℝ) ≤ (n : ℝ)/d ∧ (n : ℝ)/d < (↑(n/d : ℕ) : ℝ)+1 := by
  have h : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ h, div_lt_iff₀ h]
  constructor
  · exact_mod_cast Nat.div_mul_le_self n d
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hd

theorem dyadic_mass (P : ℕ) {d : ℕ} (hd : 0 < d) :
    |mass (Ioc P (2*P)) (fun _ => 1) d - (P:ℝ)/d| ≤ 1 := by
  unfold mass
  rw [dyadic_multiples P hd, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc,
    Nat.cast_sub (Nat.div_le_div_right (by omega : P ≤ 2*P))]
  have h := floor_error (2*P) hd
  have k := floor_error P hd
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at h
  rw [abs_le]
  constructor <;> linarith

theorem H_eq (T : ℕ) : H T = (harmonic T : ℝ) := by
  simp only [H, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

theorem H_cut {L : ℝ} (hL : 24 ≤ L) :
    let T := ⌊Real.exp (L/10)⌋₊
    1 ≤ T ∧ L/10 ≤ H T ∧ H T ≤ L := by
  have he : 1 ≤ Real.exp (L/10) := Real.one_le_exp_iff.mpr (by linarith)
  have ha := log_le_harmonic_floor _ (zero_le_one.trans he)
  have hb := harmonic_floor_le_one_add_log _ he
  rw [Real.log_exp] at ha hb
  dsimp
  rw [H_eq]
  exact ⟨(Nat.one_le_floor_iff _).mpr he, ha, by linarith⟩

theorem polynomial_margin {L : ℝ} (hL : 3000 ≤ L) :
    Real.exp (L/5) ≤ Real.exp L / L^5 := by
  have hp : 0 < L := by linarith
  have h := Real.pow_div_factorial_le_exp (4*L/5) (by positivity) 6
  norm_num [Nat.factorial] at h
  have hl : L^5 ≤ Real.exp (4*L/5) := by
    have hpos : 0 ≤ L^5 := by positivity
    have h' := mul_le_mul_of_nonneg_right hL hpos
    linarith
  rw [le_div_iff₀ (by positivity : 0 < L^5)]
  exact (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add, show L/5+4*L/5 = L by ring])

/-- The only exponential sum hypothesis in the short arc theorem.
The bound is required at integer arguments and positive harmonics only. -/
def Cancellation (P : ℕ) (θ : ℕ → ℝ) : Prop :=
  let L := Real.log P
  ∀ d : ℕ, 0 < d → (d : ℝ) ≤ Real.exp (L / 5) →
    ∀ h : ℕ, 0 < h → (h : ℝ) ≤ L →
    ‖∑ u ∈ Ioc (P/d) (2*P/d), wave (h * θ (d*u))‖ ≤ ((P : ℝ) / L^5) / d

/-- The harmonic saving and the width of the arc each give a power of log P. -/
theorem dyadic_arc {P : ℕ} {θ : ℕ → ℝ} {S : Finset ℕ} (v : ℝ)
    (hP : 0 < P) (hL : 3000 ≤ Real.log P) (hc : Cancellation P θ)
    (hs : ∀ p ∈ S, p ∈ Ioc P (2*P) ∧ p.Prime ∧
      ∃ m : ℤ, |θ p - v - m| ≤ 2 / Real.log P) :
    (S.card : ℝ) ≤ 3856 * (P : ℝ) / (Real.log P)^2 := by
  let L := Real.log P
  let T := ⌊Real.exp (L/10)⌋₊
  let J := ⌊L/12⌋₊
  change 3000 ≤ L at hL
  have hl : 0 < L := by linarith
  have hexp : Real.exp L = P := Real.exp_log (Nat.cast_pos.mpr hP)
  obtain ⟨hT, hH, hH'⟩ := H_cut (show 24 ≤ L by linarith)
  have hJ : 0 < J := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hm : L/24 ≤ (J : ℝ) := by
    have hh : L/12 < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hj : (J : ℝ) ≤ L/12 := Nat.floor_le (by positivity)
  have ht : (T : ℝ) ≤ Real.exp (L/10) := Nat.floor_le (Real.exp_pos _).le
  have htp : T ≤ P := by
    have h := ht.trans (Real.exp_le_exp.mpr (show L/10 ≤ L by linarith))
    rw [hexp] at h
    exact_mod_cast h
  have hd : ∀ d ∈ Icc 1 (T^2), (d : ℝ) ≤ Real.exp (L/5) := by
    intro d h
    calc
      _ ≤ (T : ℝ)^2 := by exact_mod_cast (mem_Icc.mp h).2
      _ ≤ (Real.exp (L/10))^2 := by gcongr
      _ = _ := by rw [sq, ← Real.exp_add, show L/10 + L/10 = L/5 by ring]
  have hp : ∀ p ∈ S, p ∈ Ioc P (2*P) ∧ p.Prime ∧ T < p ∧
      ∃ m : ℤ, |θ p - v - m| ≤ 1 / (6 * (J : ℝ)) := by
    intro p h
    obtain ⟨hi, hq, m, hm'⟩ := hs p h
    refine ⟨hi, hq, htp.trans_lt (mem_Ioc.mp hi).1, m, hm'.trans ?_⟩
    rw [div_le_div_iff₀ hl (by positivity)]
    linarith
  have h0 (d : ℕ) (h : d ∈ Icc 1 (T^2)) :
      |mass (Ioc P (2*P)) (fun _ => 1) d - (P : ℝ)/d| ≤ ((P:ℝ)/L^5)/d := by
    have hd0 : 0 < d := (mem_Icc.mp h).1
    refine (dyadic_mass P hd0).trans ((one_le_div (by positivity : (0:ℝ) < d)).mpr ?_)
    rw [← hexp]
    exact (hd d h).trans (polynomial_margin hL)
  have hf (d : ℕ) (h : d ∈ Icc 1 (T^2)) (k : ℕ) (hk : 0 < k) (hk' : k < J) :
      ‖harmonicSum (Ioc P (2*P)) θ d k‖ ≤ ((P:ℝ)/L^5)/d := by
    have hd0 : 0 < d := (mem_Icc.mp h).1
    unfold harmonicSum
    rw [dyadic_multiples P hd0]
    exact hc d hd0 (hd d h) k hk ((Nat.cast_le.mpr hk'.le).trans (by linarith : (J:ℝ) ≤ L))
  refine (short_arc v hT hJ (Nat.cast_nonneg P) (by positivity) hp h0 hf).trans ?_
  have ht' : 0 < H T := H_pos hT
  change L/10 ≤ H T at hH
  change H T ≤ L at hH'
  calc
    _ ≤ 16 * (P / ((L / 24) * (L / 10)) + ((P:ℝ) / L^5) * L^3) := by gcongr
    _ = 3856 * (P : ℝ) / L^2 := by field_simp; ring

end MaxOrder.Sieve
