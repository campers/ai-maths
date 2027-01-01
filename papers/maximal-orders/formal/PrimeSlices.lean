module

public import PrimeWindows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Main
open Finset Real

/-- The primes receiving exactly the exponent j. -/
def slice (x Z : ℝ) (r j : ℕ) :=
  (primes 1 x).filter fun p => ⌊Sieve.level Z r p⌋₊ = j

theorem level_iff {p r j : ℕ} {Z : ℝ} (hp : p.Prime) (hj : 1 ≤ j) :
    j ≤ ⌊Sieve.level Z r p⌋₊ ↔
      (j:ℝ)*log p ≤ Z + log (log p) + Sieve.offset r p := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  rw [← le_div_iff₀ hl]
  change j ≤ ⌊Sieve.level Z r p⌋₊ ↔ (j:ℝ) ≤ Sieve.level Z r p
  constructor
  · intro he
    exact (Nat.le_floor_iff (Nat.pos_of_floor_pos (hj.trans he : 0 < _)).le).mp he
  · exact Nat.le_floor

namespace Strip

variable {R Z B δ ε V x : ℝ} {r j : ℕ}

theorem inner_level (h : Strip R Z B δ ε V j) (hr : r ≤ 2)
    {p : ℕ} (hp : p.Prime)
    (ha : leftCut Z R j < (p:ℝ)) (hb : (p:ℝ) ≤ rightCut (1-δ) B V j) :
    ⌊Sieve.level Z r p⌋₊ = j := by
  have h0 : 0 < leftCut Z R j := exp_pos _
  have ht := (log_lt_log h0 ha)
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hm := log_le_log (h0.trans ha) hb
  have hs := h.toScale
  have hd : 0 < 1-δ := by linarith [hs.dtiny]
  have hu : 1-δ ≤ 2 := by linarith [hs.dpos]
  have h1 := h.hj
  apply Nat.le_antisymm
  · by_contra! H
    have he := hs.upper_log hp hr ((hm.trans (h.within hd hu)).trans (by linarith [hs.zpos]))
      (by omega : 1 ≤ j+1) H
    rw [Nat.cast_add,Nat.cast_one] at he
    have hh := mul_lt_mul_of_pos_left ht h.jpos
    rw [h.left_eq] at hh
    linarith [h.left_size,hs.log_size,hs.hr]
  · rw [level_iff hp (by omega)]
    have he := mul_le_mul_of_nonneg_left hm h.jpos.le
    rw [h.right_eq hd] at he
    have hv := h.vpos
    have hh := log_le_log (mul_pos hd hv) (h.left_log.trans ht.le)
    rw [log_mul hd.ne' hv.ne'] at hh
    linarith [(Sieve.offset_any hr hp).1]

theorem inner (h : Strip R Z B δ ε V j) (hr : r ≤ 2) (hx : B ≤ x) :
    primes (leftCut Z R j) (rightCut (1-δ) B V j) ⊆ slice x Z r j := by
  intro p hp
  have hs := h.toScale
  have hv : 1/2 ≤ 1-δ := by linarith [hs.dtiny]
  have hw : 1-δ ≤ 2 := by linarith [hs.dpos]
  have h0 : 0 < leftCut Z R j := exp_pos _
  obtain ⟨ha,hb,hp'⟩ := (primes_mem h0.le (h.ordered hv)).mp hp
  have hz := hs.zpos
  have h1 : (1:ℝ) ≤ B := by rw [hs.hb]; exact one_le_exp_iff.mpr hz.le
  have hb' : rightCut (1-δ) B V j ≤ B := by
    rw [← log_le_log_iff (show 0 < rightCut (1-δ) B V j from exp_pos _) hs.bpos, hs.blog]
    exact h.within (by linarith) hw
  refine mem_filter.mpr ⟨(primes_mem zero_le_one (h1.trans hx)).mpr
    ⟨?_,hb.trans (hb'.trans hx),hp'⟩,h.inner_level hr hp' ha hb⟩
  exact_mod_cast hp'.one_lt

theorem outer_level (h : Strip R Z B δ ε V j) (hr : r ≤ 2)
    {p : ℕ} (hp : p.Prime) (hx : log p ≤ 2*Z)
    (ha : leftCut Z R j < (p:ℝ)) (hj : j ≤ ⌊Sieve.level Z r p⌋₊) :
    (p:ℝ) ≤ rightCut (1+3*δ) B V j := by
  have h0 : 0 < leftCut Z R j := exp_pos _
  have hs := h.toScale
  have hd := hs.dpos
  have hv := h.vpos
  have hj1 : 1 ≤ j := le_trans (by decide) h.hj
  have hh := hs.upper_log hp hr hx hj1 hj
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hpl : log p ≤ (1+δ)*V := by
    apply le_of_mul_le_mul_left _ h.jpos
    rw [mul_left_comm, h.eqV]
    linarith [hs.dz,hs.hr]
  have hq := log_le_log hl hpl
  rw [log_mul (by positivity) hv.ne'] at hq
  have he := (level_iff hp hj1).mp hj
  have ht := hs.log_offset (p := p) hr (h.left_size.trans (log_le_log h0 ha.le))
  have hm : (1+δ)^2 ≤ 1+3*δ := by nlinarith [hs.dtiny]
  have hu := log_le_log (by positivity) hm
  rw [log_pow] at hu
  push_cast at hu
  rw [← log_le_log_iff (h0.trans ha) (show 0 < rightCut (1+3*δ) B V j from exp_pos _)]
  apply le_of_mul_le_mul_left _ h.jpos
  rw [h.right_eq (by positivity)]
  linarith

theorem outer (h : Strip R Z B δ ε V j) (hr : r ≤ 2) (hx : 1 ≤ x) (hx' : log x ≤ 2*Z)
    (p : ℕ) (hp : p ∈ slice x Z r j) :
    p.Prime ∧ (p:ℝ) ≤ rightCut (1+3*δ) B V j := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨ha,hb,hp'⟩ := (primes_mem zero_le_one hx).mp h1
  refine ⟨hp',?_⟩
  rcases le_or_gt (p:ℝ) (leftCut Z R j) with hl|hl
  · exact hl.trans (h.ordered (by linarith [h.toScale.dpos]))
  exact h.outer_level hr hp' ((log_le_log (zero_lt_one.trans ha) hb).trans hx') hl h2.ge

/-- A simultaneous bound for all exponent slices, including their endpoints. -/
theorem slice_bounds (h : Strip R Z B δ ε V j) (hr : r ≤ 2) (h1 : 1 ≤ x)
    (hx : B ≤ x) (hx' : log x ≤ 2*Z) :
    (1-3*δ)*(B/j) ≤ mass j (slice x Z r j) ∧
    mass j (slice x Z r j) ≤ (1+7*δ)*(B/j) := by
  have hd := h.toScale.dpos
  have hd' := h.toScale.dtiny
  exact ⟨(h.band (q := 1-δ) (by linarith) (by linarith)).lower (h.inner hr hx),
    (h.band (q := 1+3*δ) (by linarith) (by linarith)).upper (h.outer hr h1 hx')⟩

end Strip
end MaxOrder.Main
