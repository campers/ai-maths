module

public import Farey

/-! A uniform lower bound for the number of primitive pairs in an annular rectangle. -/

public section
namespace Sumsets
open Finset

private def box (m n : ℕ) : Finset (ℕ × ℕ) := Icc 1 m ×ˢ Icc 1 n

private theorem box_card (m n : ℕ) : (box m n).card = m * n := by
  simp [box, Nat.card_Icc]

private theorem in_box {m n : ℕ} {a : ℕ × ℕ} :
    a ∈ box m n ↔ (1 ≤ a.1 ∧ a.1 ≤ m) ∧ 1 ≤ a.2 ∧ a.2 ≤ n := by
  simp [box]

/-- First term 1/4, then telescope 1/(d-1) - 1/d. -/
private theorem series (n : ℕ) :
    ∑ d ∈ Icc 2 n, 1 / (d : ℝ)^2 ≤ 3 / 4 := by
  have h (k : ℕ) (hk : 2 ≤ k) :
      (∑ d ∈ Icc 2 k, 1 / (d : ℝ)^2) ≤ 3/4 - 1 / (k : ℝ) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [sum_Icc_succ_top (by omega)]
      push_cast
      have ht : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have : 1 / ((k : ℝ)+1)^2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ)+1) := by
        field_simp
        linarith
      linarith only [this, ih]
  by_cases hn : 2 ≤ n
  · exact (h n hn).trans (sub_le_self _ (by positivity))
  · rw [Icc_eq_empty_of_lt (by omega), sum_empty]
    norm_num

private def multiples (m n d : ℕ) : Finset (ℕ × ℕ) :=
  (box (m/d) (n/d)).image fun a => (a.1*d, a.2*d)

private theorem multiples_bound (m n d : ℕ) (hd : 0 < d) :
    ((multiples m n d).card : ℝ) ≤ (m : ℝ) * n * (1 / (d : ℝ)^2) := by
  unfold multiples
  have h := card_image_le (s := box (m/d) (n/d)) (f := fun a => (a.1*d, a.2*d))
  rw [box_card] at h
  apply (Nat.cast_le.mpr h).trans
  push_cast
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp
  have hm : (↑(m/d) : ℝ) * d ≤ m := by exact_mod_cast Nat.div_mul_le_self m d
  have hn : (↑(n/d) : ℝ) * d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  nlinarith only [mul_le_mul hm hn (by positivity) (by positivity)]

private theorem discard (m n : ℕ) :
    (((Icc 2 n).biUnion (multiples m n)).card : ℝ) ≤ (m : ℝ)*n*(3/4) := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ d ∈ Icc 2 n, (m : ℝ) * n * (1 / (d : ℝ)^2) :=
      sum_le_sum fun d hd => multiples_bound m n d (lt_of_lt_of_le (by decide) (mem_Icc.mp hd).1)
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact series n

/-- Primitive coefficient pairs with m < k ≤ 8m and 1 ≤ j ≤ n. -/
def primitive (m n : ℕ) : Finset (ℕ × ℕ) :=
  (box (8*m) n).filter fun a => m < a.1 ∧ Nat.Coprime a.1 a.2

theorem primitive_iff {m n : ℕ} {a : ℕ × ℕ} :
    a ∈ primitive m n ↔
    (m < a.1 ∧ a.1 ≤ 8*m) ∧ (1 ≤ a.2 ∧ a.2 ≤ n) ∧ Nat.Coprime a.1 a.2 := by
  rw [primitive, mem_filter, in_box]
  exact ⟨fun h => ⟨⟨h.2.1,h.1.1.2⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨⟨Nat.zero_le m |>.trans_lt h.1.1,h.1.2⟩,h.2.1⟩,h.1.1,h.2.2⟩⟩

theorem primitive_count (m n : ℕ) : m*n ≤ (primitive m n).card := by
  let E := (Icc 2 n).biUnion (multiples (8*m) n)
  have cover : box (8*m) n ⊆ (primitive m n ∪ box m n) ∪ E := by
    intro a ha
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := in_box.mp ha
    by_cases ht : m < a.1
    · by_cases hc : Nat.Coprime a.1 a.2
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha, ht, hc⟩))
      let d := Nat.gcd a.1 a.2
      have hd : 0 < d := Nat.gcd_pos_of_pos_right _ h₃
      have ha₁ : d ∣ a.1 := Nat.gcd_dvd_left _ _
      have ha₂ : d ∣ a.2 := Nat.gcd_dvd_right _ _
      have hb : d ≤ a.2 := Nat.le_of_dvd h₃ ha₂
      have he : d ≠ 1 := hc
      apply mem_union_right
      refine mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨by omega, hb.trans h₄⟩, ?_⟩
      apply mem_image.mpr
      refine ⟨(a.1/d,a.2/d), in_box.mpr ⟨⟨Nat.div_pos (Nat.le_of_dvd h₁ ha₁) hd,
        Nat.div_le_div_right h₂⟩, Nat.div_pos hb hd, Nat.div_le_div_right h₄⟩, ?_⟩
      exact Prod.ext (Nat.div_mul_cancel ha₁) (Nat.div_mul_cancel ha₂)
    · exact mem_union_left _ (mem_union_right _
        (in_box.mpr ⟨⟨h₁,le_of_not_gt ht⟩,h₃,h₄⟩))
  have h := (card_le_card cover).trans ((card_union_le _ _).trans
    (add_le_add_left (card_union_le _ _) _))
  rw [box_card, box_card] at h
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  have hE : (E.card : ℝ) ≤ (↑(8*m : ℕ) : ℝ)*n*(3/4) := discard _ _
  push_cast at h' hE
  have : (m : ℝ)*n ≤ (primitive m n).card := by linarith only [h',hE]
  exact_mod_cast this

end Sumsets
