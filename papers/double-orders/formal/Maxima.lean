module

public import IntegralOrder
public import PermutationOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Packing
open Finset Real

open scoped MatrixGroups

def finiteOrders (H : Type) [Monoid H] : Set ℕ :=
  {m | ∃ x : H, IsOfFinOrder x ∧ orderOf x = m}

/-- Landau's function, defined on the permutation group. -/
def g (n : ℕ) := sSup (finiteOrders (Equiv.Perm (Fin n)))

/-- Greatest finite order in the integral general linear group. -/
def G (n : ℕ) := sSup (finiteOrders (GL (Fin n) ℤ))

theorem maximum {H : Type} [Monoid H] {n : ℕ} {i : Bool}
    (he : ∀ {m : ℕ}, 0 < m → ((∃ x : H, orderOf x = m) ↔ expense i m ≤ n)) :
    IsGreatest (finiteOrders H) (sSup (finiteOrders H)) ∧
    0 < sSup (finiteOrders H) ∧ log (sSup (finiteOrders H) : ℕ) = optimum i n := by
  obtain ⟨m,hm,hcost,hlog⟩ := choices_iff.mp (attained i n).1
  obtain ⟨x,hx⟩ := (he hm).mpr hcost
  have h : IsGreatest (finiteOrders H) m := by
    refine ⟨⟨x,?_,hx⟩,?_⟩
    · exact orderOf_pos_iff.mp (hx.symm ▸ hm)
    rintro a ⟨y,hy,rfl⟩
    have hp := orderOf_pos_iff.mpr hy
    have hle := (attained i n).2 (choices_iff.mpr
      ⟨_,hp,(he hp).mp ⟨y,rfl⟩,rfl⟩)
    rw [← hlog] at hle
    exact_mod_cast (log_le_log_iff (by exact_mod_cast hp) (by exact_mod_cast hm)).mp hle
  rw [h.csSup_eq]
  exact ⟨h,hm,hlog⟩

theorem g_max (n : ℕ) : IsGreatest (finiteOrders (Equiv.Perm (Fin n))) (g n) ∧
    0 < g n ∧ log (g n) = optimum false n :=
  maximum fun h => permutation_iff h

theorem G_max {n : ℕ} (hn : 0 < n) : IsGreatest (finiteOrders (GL (Fin n) ℤ)) (G n) ∧
    0 < G n ∧ log (G n) = optimum true n :=
  maximum fun h => integral_iff h hn

theorem log_ratio {n : ℕ} (hn : 0 < n) :
    log ((G n : ℝ) / g n) = optimum true n - optimum false n := by
  obtain ⟨_,hp,he⟩ := G_max hn
  obtain ⟨_,hp',he'⟩ := g_max n
  rw [log_div (by positivity) (by positivity),he,he']

end MaxOrder.Packing
