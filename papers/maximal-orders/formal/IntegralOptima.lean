module

public import Swap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Packing
open Finset Real Main

open Filter

variable {R Z B δ ε : ℝ} {n : ℕ} {i : Bool}

/-- At the first excess price, the fractional loss is bounded independently
of dimension for each of the two integer optimization problems. -/
theorem round_at (s : Scale R Z B δ ε) (hr : 4^100 ≤ R) (hc : Crossing i n B) :
    dual i n B ≤ optimum i n + 68 := by
  obtain ⟨S,h⟩ := anchor (scale_large s) hc
  obtain ⟨a,b,P,Q,hp,hq,h1,h2,hd,hin⟩ := two_rows s hr i
  have ht : ((n:ℝ)-outlay i S)/B ≤ 4*Z := by
    rw [div_le_iff₀ s.bpos,← s.blog]
    exact h.left
  obtain ⟨k,hk,hk',hk''⟩ := exchange_size (size_z s) h1 h2
    (div_nonneg (sub_nonneg.mpr h.room) s.bpos.le) ht
  obtain ⟨P',hp',hp''⟩ := exists_subset_card_eq (show k ≤ P.card by
    exact_mod_cast hk.trans hp.supply)
  obtain ⟨Q',hq',hq''⟩ := exists_subset_card_eq (show k ≤ Q.card by
    exact_mod_cast hk.trans hq.supply)
  rw [h.optimum_at]
  exact swap (fun u hu => selection_valid i B u (h.hout hu))
    (fun u hu => hp.ok u (hp' hu)) (hq'.trans (hin.trans h.hin))
    (hd.mono hp' h.hout) hp'' hq''
    (fun u hu => hp.cost u (hp' hu)) (fun u hu => hq.cost u (hq' hu))
    (fun u hu => hp.value u (hp' hu)) (fun u hu => hq.value u (hq' hu))
    s.bpos hk' hk''

theorem compare_dual (s : Scale R Z B δ ε) (hr : 4^100 ≤ R) (n : ℕ) :
    |dual true n B - dual false n B - R| ≤ 600*R/log R := by
  have hb : 1 ≤ B := by linarith [scale_large s]
  have hl := s.total_error hr (r := 1) (by decide) hb le_rfl
    (by linarith [s.blog,s.zpos]) (top_log s).1
  have hu := s.total_error hr (r := 2) (by decide) (hb.trans (top_log s).1)
    (top_log s).1 (top_log s).2 le_rfl
  have hd := dual_gap s n
  rw [abs_le] at hl hu ⊢
  constructor <;> linarith [hd.1,hd.2]

theorem price_accuracy (s : Scale R Z B δ ε) (hn : 16 ≤ n) (hc : Crossing i n B) :
    (600*R/log R + 80)*log (log (log n)) ≤ 3000*log (log n) := by
  have hx := budget_logs hn (scale_large s) hc
  rw [s.blog,s.zlog] at hx
  have hr := s.hr
  have hl : 0 < log R := log_pos (by linarith)
  have h0 : 0 < log (log n) := by linarith
  have hh : log (log (log n)) ≤ 2*log R := by
    have hle : log (log n) ≤ R^2 := by nlinarith
    have h := log_le_log h0 hle
    rw [log_pow] at h
    norm_num at h
    exact h
  have he : 0 ≤ 600*R / log R + 80 := by have := s.rpos; positivity
  apply (mul_le_mul_of_nonneg_left hh he).trans
  have ht : 600*R/log R * log R = 600*R := div_mul_cancel₀ _ hl.ne'
  linarith [log_le_self s.rpos.le]

theorem opt_gap (s : Scale R Z B δ ε) (hr : 4^100 ≤ R)
    (hn : 16 ≤ n) (hc : Crossing i n B) :
    let H := (optimum true n - optimum false n) / log (log n) - 1
    (i = false → H ≤ 3000/log (log (log n))) ∧
    (i = true → -(3000/log (log (log n))) ≤ H) := by
  have hx := budget_logs hn (scale_large s) hc
  rw [s.blog,s.zlog] at hx
  have hy : 1 < log (log n) := by linarith [s.hr]
  have hz := log_pos hy
  have ht : 0 < log (log n) := by linarith
  have ha : 600*R/log R+80 ≤ 3000/log (log (log n))*log (log n) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hz]
    exact price_accuracy s hn hc
  have h1 := abs_le.mp (compare_dual s hr n)
  have h2 := round_at s hr hc
  dsimp only
  rw [sub_le_iff_le_add,div_le_iff₀ ht,le_sub_iff_add_le,le_div_iff₀ ht]
  constructor
  · rintro rfl
    linarith [opt_le_dual s.bpos true n,h1.2]
  rintro rfl
  linarith [opt_le_dual s.bpos false n,h1.1]

theorem suitable (hin : PsiBound) : ∀ᶠ n : ℕ in atTop, ∀ i : Bool,
    ∃ R Z B δ ε, Scale R Z B δ ε ∧ 4^100 ≤ R ∧ Crossing i n B := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((scales hin).and (eventually_ge_atTop (4^100:ℝ)))
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_cross (exp (exp r))] with n hn he
  intro i
  obtain ⟨b,hb⟩ := crossing hn i
  have h := he i b hb
  have hp := (exp_pos _).trans h
  have h1 := log_lt_log (exp_pos _) h
  rw [log_exp] at h1
  have hp' := (exp_pos _).trans h1
  have h2 := log_lt_log (exp_pos _) h1
  rw [log_exp] at h2
  obtain ⟨s,hu⟩ := hr _ h2.le
  rw [exp_log hp',exp_log hp] at s
  exact ⟨_,_,_,_,_,s,hu,hb⟩

theorem integer_rate (hin : PsiBound) :
    ∀ᶠ n : ℕ in atTop,
    |(optimum true n - optimum false n) / log (log n) - 1| ≤
      3000/log (log (log n)) := by
  filter_upwards [eventually_ge_atTop (16:ℕ),suitable hin] with n hn hs
  obtain ⟨_,_,_,_,_,s,h,hc⟩ := hs true
  obtain ⟨_,_,_,_,_,s',h',hc'⟩ := hs false
  exact abs_le.mpr ⟨(opt_gap s h hn hc).2 rfl,(opt_gap s' h' hn hc').1 rfl⟩

end MaxOrder.Packing
