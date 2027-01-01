module

public import ProductCascade

/-! If two parameters stay in the same box their scaled separation doubles at each step. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node



@[expose] def SmallInverse (d : ℝ) (f : Param → ℝ) :=
  ∀ u, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v,
    |f u-f v| < δ → |u.val-v.val| ≤ ε * |f u-f v|^d

variable {d C : ℝ} {f : Param → ℝ}

theorem inverse_estimate (hC : 0 < C)
    (E : ℕ → Param → Param → Prop) (A : ℕ → Param → Param → ℝ)
    (h₀ : ∀ u v, E 0 u v ∧ A 0 u v = C*|u.val-v.val|)
    (hb : ∀ n u v, A n u v ≤ C)
    (hs : ∀ n u, ∃ δ : ℝ, 0 < δ ∧ ∀ v, E n u v →
      (δ ≤ |f u-f v| ∧ A n u v ≤ 8388608*|f u-f v|^d) ∨
      (E (n+1) u v ∧ 2*A n u v ≤ A (n+1) u v)) : SmallInverse d f := by
  have hu n u v (he : E n u v) : A n u v ≤ 8388608*|f u-f v|^d := by
    by_contra! hf
    have hp : 0 < A n u v := lt_of_le_of_lt (by positivity) hf
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C/A n u v) (by norm_num : (1:ℝ) < 2)
    have ha (j : ℕ) : E (n+j) u v ∧ 2^j*A n u v ≤ A (n+j) u v := by
      induction j with
      | zero => simpa using he
      | succ j ih =>
        obtain ⟨_,_,hh⟩ := hs (n+j) u
        have h₁ := (le_mul_of_one_le_left hp.le
          (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))).trans ih.2
        obtain ⟨hx,h₂⟩ := (hh v ih.1).resolve_left
          (fun h => hf.not_ge (h₁.trans h.2))
        rw [pow_succ',mul_assoc]
        exact ⟨hx,(mul_le_mul_of_nonneg_left ih.2 (by norm_num)).trans h₂⟩
    exact (not_lt_of_ge ((ha k).2.trans (hb _ _ _))) ((div_lt_iff₀ hp).mp hk)
  intro u ε hε
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (8388608/(C*ε)) (by norm_num : (1:ℝ) < 2)
  have hlocal (j : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ v, |f u-f v| < δ →
      E j u v ∧ 2^j*A 0 u v ≤ A j u v := by
    induction j with
    | zero => exact ⟨1,one_pos,fun v _ => ⟨(h₀ u v).1,by simp⟩⟩
    | succ j ih =>
      obtain ⟨t,ht,hh⟩ := ih
      obtain ⟨δ,hδ,hh'⟩ := hs j u
      refine ⟨min t δ,lt_min ht hδ,?_⟩
      intro v hv
      obtain ⟨he,hg⟩ := hh v (lt_min_iff.mp hv).1
      obtain ⟨he',hg'⟩ := (hh' v he).resolve_left
        (fun h => (lt_min_iff.mp hv).2.not_ge h.1)
      rw [pow_succ',mul_assoc]
      exact ⟨he',(mul_le_mul_of_nonneg_left hg (by norm_num)).trans hg'⟩
  obtain ⟨δ,hδ,hh⟩ := hlocal n
  refine ⟨δ,hδ,?_⟩
  intro v hv
  obtain ⟨he,ha⟩ := hh v hv
  rw [(h₀ u v).2] at ha
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n*C by positivity)
  rw [mul_assoc]
  apply (ha.trans (hu n u v he)).trans
  rw [← mul_assoc,mul_assoc ((2:ℝ)^n)]
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by positivity)).mp hn).le (by positivity)

theorem length_le {X Y : Box} (hl : 0 < Y.l) (h : Y.body ⊆ X.body) : Y.l ≤ X.l := by
  have he (x : ℝ) (hx : |x-Y.c| ≤ 2*Y.l) : |x-X.c| ≤ 2*X.l := h hx
  have h₁ := abs_le.mp (he (Y.c-2*Y.l) (abs_le.mpr (by constructor <;> linarith)))
  have h₂ := abs_le.mp (he (Y.c+2*Y.l) (abs_le.mpr (by constructor <;> linarith)))
  linarith

end Sumsets.MulGrid
