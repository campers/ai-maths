module

public import ChampionMaximum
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

theorem at_cost {B : ℝ} (hb : 0 < B) (i : Bool) {d : ℕ} (hd : expense i (champion i B) = d) :
    optimum i d = log (champion i B) := by
  have hp := champion_pos i B
  apply le_antisymm
  · obtain ⟨m,hm,hc,he⟩ := choices_iff.mp (attained i d).1
    rw [← he]
    exact log_le_log (by positivity) (by exact_mod_cast champion_record hb i hm (hc.trans_eq hd.symm))
  exact (attained i d).2 (choices_iff.mpr ⟨_,hp,hd.le,rfl⟩)

theorem at_zero {i : Bool} {m : ℕ} (hm : 0 < m) (he : expense i m = 0) :
    log m ≤ optimum i 1 :=
  (attained i 1).2 (choices_iff.mpr ⟨_,hm,by rw [he];simp,rfl⟩)

theorem permutation_champion {B : ℝ} (hb : 0 < B) (h : g 1 < champion false B) :
    ∃ d : ℕ, 0 < d ∧ g d = champion false B := by
  let m := champion false B
  have hm := champion_pos false B
  have hx := g_max 1
  have h' := log_lt_log (show 0 < (g 1 : ℝ) by exact_mod_cast hx.2.1)
    (show (g 1 : ℝ) < m by exact_mod_cast h)
  rw [hx.2.2] at h'
  let d := cycleCost m
  have he : expense false m = (d:ℝ) := cycleCost_eq m
  have hd : 0 < d := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero] at he
    exact h'.not_ge (at_zero hm he)
  have he' := (g_max d).2.2.trans (at_cost hb false he)
  have h1 := (g_max d).2.1
  refine ⟨d,hd,?_⟩
  exact_mod_cast log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast h1))
    (Set.mem_Ioi.mpr (by exact_mod_cast hm)) he'

theorem matrix_champion {B : ℝ} (hb : 0 < B) (h : G 1 < champion true B) :
    ∃ d : ℕ, 0 < d ∧ G d = champion true B := by
  let m := champion true B
  have hm := champion_pos true B
  have hx := G_max Nat.one_pos
  have h' := log_lt_log (show 0 < (G 1 : ℝ) by exact_mod_cast hx.2.1)
    (show (G 1 : ℝ) < m by exact_mod_cast h)
  rw [hx.2.2] at h'
  let d := TorsionCount.weight m
  have he : expense true m = (d:ℝ) := weight_cost m
  have hd : 0 < d := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero] at he
    exact h'.not_ge (at_zero hm he)
  have he' := (G_max hd).2.2.trans (at_cost hb true he)
  have h1 := (G_max hd).2.1
  refine ⟨d,hd,?_⟩
  exact_mod_cast log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast h1))
    (Set.mem_Ioi.mpr (by exact_mod_cast hm)) he'

/-- The two ranges in the first question after Nicolas's Proposition 2.
The dimensions may differ. -/
theorem double_intersection :
    (Set.image G (Set.Ici 1) ∩ Set.image (fun d => 2*g d) (Set.Ici 1)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨r,hr⟩ := champion_large true (max M (G 1))
  obtain ⟨s,hs⟩ := champion_large false (g 1)
  obtain ⟨B,hb,he⟩ := unbounded_double (max 0 (max r s))
  have hp := lt_of_le_of_lt (le_max_left ..) hb
  obtain ⟨h1,h2⟩ := max_lt_iff.mp (hr B (lt_of_le_of_lt
    ((le_max_left ..).trans (le_max_right ..)) hb))
  have h3 := hs B (lt_of_le_of_lt ((le_max_right ..).trans (le_max_right ..)) hb)
  obtain ⟨d,hd,hg⟩ := permutation_champion hp h3
  obtain ⟨e,hh,hG⟩ := matrix_champion hp h2
  refine ⟨champion true B,⟨⟨e,hh,hG⟩,⟨d,hd,?_⟩⟩,h1⟩
  exact (congrArg (fun m : ℕ => 2*m) hg).trans he.symm

end MaxOrder.Doubles
