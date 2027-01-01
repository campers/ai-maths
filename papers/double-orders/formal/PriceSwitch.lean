module

public import SwitchCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Doubles
open Finset Real Packing

/-- The logarithms of the two marginal prices differ by width p. -/
theorem odd_rates {p : ℕ} (hp : p.Prime) (he : p ≠ 2) (k : ℕ) :
    rate true (p,k) = rate false (p,k) / ((p:ℝ)/(p-1)) ∧
    log (rate false (p,k)) =
      if k = 0 then edge p + width p else edge p + k*log p := by
  have hh := cast_ge hp
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have hl := logp hp
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    rw [rate,rate,(fee_first hp).1,(fee_first hp).2,ite_eq_right he,gain]
    change ((p:ℝ)-1)/log p = _ ∧ log ((p:ℝ)/log p) = _
    rw [ite_eq_left rfl,edge,width,log_div h0.ne' hl.ne',log_div h1.ne' hl.ne',
      log_div h0.ne' h1.ne']
    constructor
    · field_simp
    ring
  have heq : fee false (p,k) = (p:ℝ)^k * (p-1) := by
    rw [fee_high hp false h (by simp),mult,pow_succ]
    simp only [Bool.false_eq_true,ite_false,pow_one]
    field_simp
  rw [rate,rate,heq,fee_high hp true h (by simp [he]),gain]
  change ((p:ℝ)^(k+1) * (1-1/(p:ℝ))^2) / log p = _ ∧
    log ((p:ℝ)^k * (p-1) / log p) = _
  rw [ite_eq_right h.ne',edge,log_div (mul_pos (by positivity) h1).ne' hl.ne',
    log_mul (by positivity) h1.ne',log_pow,log_div h1.ne' hl.ne']
  constructor
  · rw [pow_succ];field_simp
  ring

theorem extra {p k : ℕ} {z : ℝ} (hp : p.Prime) (he : p ≠ 2)
    (h1 : (p,k) ∈ selection true (exp z)) (h0 : (p,k) ∉ selection false (exp z)) :
    z ∈ periodic p ∨ z ∈ first p := by
  have hx := (mem_selection.mp h1).2
  have hy : exp z < rate false (p,k) :=
    lt_of_not_ge (fun h => h0 (mem_selection.mpr ⟨hp,h⟩))
  have hr := (exp_pos z).trans hy
  have hl := cast_ge hp
  have hh : 0 < (p:ℝ)/(p-1) := by
    exact div_pos (by linarith) (by linarith)
  obtain ⟨ht,hf⟩ := odd_rates hp he k
  rw [ht,← log_le_log_iff (div_pos hr hh) (exp_pos z),log_div hr.ne' hh.ne',
    log_exp,hf,← width] at hx
  rw [← log_lt_log_iff (exp_pos z) hr,log_exp,hf] at hy
  by_cases h : k = 0
  · rw [ite_eq_left h] at hx hy
    exact Or.inr ⟨by linarith,hy⟩
  rw [ite_eq_right h] at hx hy
  left
  refine periodic_mem.mpr ⟨k,?_⟩
  rw [Int.cast_natCast,start]
  constructor <;> linarith

def pool (T : ℝ) :=
  ((selection true (exp T)).image Prod.fst).filter fun p => 5 ≤ p

theorem pool_ok {T : ℝ} (ht : 16 ≤ T) :
    ∀ p ∈ pool T, p.Prime ∧ 5 ≤ p ∧ log p ≤ 4*T := by
  intro p hp
  obtain ⟨ha,h5⟩ := mem_filter.mp hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  have hh := selected_gain (by linarith [add_one_le_exp T] : 16 ≤ exp T) hu
  rw [log_exp] at hh
  exact ⟨selection_valid _ _ u hu,h5,hh⟩

theorem outside_odd {T z : ℝ} (hz : z ∈ Set.Ico 0 T)
    (h : z ∉ cover T (pool T)) {p k : ℕ} (he : p ≠ 2)
    (hu : (p,k) ∈ selection true (exp z)) : (p,k) ∈ selection false (exp z) := by
  by_contra h0
  have hp : p.Prime := selection_valid _ _ _ hu
  have hv := extra hp he hu h0
  apply h
  by_cases h3 : p = 3
  · subst p
    exact Or.inl (hv.imp_left fun hn => ⟨hz,hn⟩)
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp
    omega
  have hn : p ∈ pool T := mem_filter.mpr ⟨mem_image.mpr
    ⟨(p,k),selection_mono _ (exp_le_exp.mpr hz.2.le) hu,rfl⟩,hp5⟩
  rcases hv with hv|hv
  · by_cases hh : z ∈ periodic 3
    · exact Or.inl (Or.inl ⟨hz,hh⟩)
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨p,hn,Or.inl ⟨⟨hz,hv⟩,hh⟩⟩)
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨p,hn,Or.inr hv⟩)

end MaxOrder.Doubles
