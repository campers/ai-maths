module

public import ProductExact
public import StrictBound

/-! A uniform answer to Problem 5, independent of exact sumset membership. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open scoped Pointwise ENNReal MeasureTheory

variable {r s z : ℝ} {A B : Set ℝ}

/-- For exponents at least r the most restrictive pair is (r,∞). -/
theorem least_pair (hr : 2 ≤ r) (ha : AtLeast r A) (hb : AtLeast r B) :
    Exact r * {x | Liouville x} ⊆ A * B := by
  apply compl_subset_compl.mp
  rw [(product_criterion r hr).2.1]
  rcases ha with ⟨a,ha,rfl⟩|rfl <;> rcases hb with ⟨b,hb,rfl⟩|rfl
  · rcases le_total a b with he|he
    · rw [((product_criterion a (hr.trans ha)).1 b he).1]
      exact union_subset_union_right _ (by
        rintro _ ⟨t,K,h₁,h₂,_,h₃⟩
        exact ⟨t,K,ha.trans_lt h₁,h₂,h₃⟩)
    · rw [mul_comm,((product_criterion b (hr.trans hb)).1 a he).1]
      exact union_subset_union_right _ (by
        rintro _ ⟨t,K,h₁,h₂,_,h₃⟩
        exact ⟨t,K,hb.trans_lt h₁,h₂,h₃⟩)
  · rw [(product_criterion a (hr.trans ha)).2.1]
    exact union_subset_union_right _ (by
      rintro _ ⟨t,K,h₁,h₂,h₃⟩
      exact ⟨t,K,ha.trans_lt h₁,h₂,h₃⟩)
  · rw [mul_comm,(product_criterion b (hr.trans hb)).2.1]
    exact union_subset_union_right _ (by
      rintro _ ⟨t,K,h₁,h₂,h₃⟩
      exact ⟨t,K,hb.trans_lt h₁,h₂,h₃⟩)
  · rw [two_liouville]
    intro x hx
    exact Or.inl (not_not.mp hx)

theorem zero_blocks {t K : ℝ} (hk : 0 < K) : Blocks 0 t K := by
  filter_upwards [eventually_ge_atTop 1] with P hp
  refine ⟨0,by simpa using Real.one_le_rpow hp hk.le,?_⟩
  have hP := zero_lt_one.trans_le hp
  simp only [Rat.cast_zero,sub_zero,abs_zero,Rat.den_zero,Nat.cast_one,mul_one]
  positivity

theorem worst_compl (hr : 2 ≤ r) :
    (Exact r * {x | Liouville x})ᶜ = ObstructionInf r := by
  rw [(product_criterion r hr).2.1]
  exact union_eq_self_of_subset_left (singleton_subset_iff.mpr
    ⟨r+1,1,by linarith,zero_lt_one,zero_blocks zero_lt_one⟩)

theorem all_from (hr : 2 ≤ r) :
    {z | ∀ A B : Set ℝ, AtLeast r A → AtLeast r B → z ∈ A * B} =
      Exact r * {x | Liouville x} :=
  Subset.antisymm (fun _ hx => hx _ _ (Or.inl ⟨r,le_rfl,rfl⟩) (Or.inr rfl))
    (fun _ hx _ _ ha hb => least_pair hr ha hb hx)

theorem contains_lower (hr : 2 ≤ r) (ha : AtLeast r A) (hb : AtLeast r B)
    {u : ℝ} (hu : 2 ≤ u) (hle : u ≤ r) : Exact u ⊆ A * B := by
  refine Subset.trans ?_ (least_pair hr ha hb)
  rw [← compl_compl (Exact r * _),worst_compl hr]
  intro z hz
  rintro ⟨t,K,ht,hk,h⟩
  have hp : 0 < t := by linarith
  have he := block_link le_rfl hp (div_pos hp (by linarith : 0 < K+1))
    (by rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0 < K+1)]; linarith) h
  have hi := (finite_agreement hu ▸ hz : z ∈ W u).1
  exact (hle.trans_lt ht).not_ge ((show IsLUB (RationalOrders z) u from hz).1
    (Back.linked_order hp.le (by positivity) hi he))

theorem sub_obstruction (hr : 2 ≤ r) (ha : AtLeast r A) (hb : AtLeast r B) :
    (A*B)ᶜ ⊆ ObstructionInf r := by
  rw [← worst_compl hr]
  exact compl_subset_compl.mpr (least_pair hr ha hb)

theorem critical_null (hr : 2 ≤ r) (ha : AtLeast r A) (hb : AtLeast r B) :
    μH[2/r] ((A*B)ᶜ) = 0 :=
  MeasureTheory.measure_mono_null (sub_obstruction hr ha hb) (Back.measure_zero_inf hr)

theorem bound (hr : 2 ≤ r) (ha : AtLeast r A) (hb : AtLeast r B) :
    dimH ((A*B)ᶜ) ≤ ENNReal.ofReal (2/r) :=
  (dimH_mono (sub_obstruction hr ha hb)).trans (Back.obstruction_dim_inf hr)

theorem problem_five : ProblemFive := by
  refine ⟨fun _ hr _ _ ha hb => ⟨fun _ hu hle => contains_lower hr ha hb hu hle,
    bound hr ha hb,critical_null hr ha hb⟩,?_⟩
  intro ε he
  obtain ⟨R,hR⟩ := exists_gt (max 2 (2/ε))
  have h₁ := (le_max_left _ _).trans_lt hR
  have h₂ := (le_max_right _ _).trans_lt hR
  refine ⟨R,h₁.le,fun _ _ ha hb => (bound h₁.le ha hb).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff he).mpr ?_)⟩
  rw [div_lt_iff₀ (by linarith : 0 < R),mul_comm]
  exact (div_lt_iff₀ he).mp h₂

/-- The rational witnesses use fixed finite powers. A countable cofinal
sequence therefore detects all the omitted values, including zero. -/
theorem ray_union (hr : 2 ≤ r) :
    (Exact r * {x | Liouville x})ᶜ = ⋃ n : ℕ, (Exact r * Exact (r+n))ᶜ := by
  rw [worst_compl hr]
  apply Subset.antisymm
  · rintro z ⟨t,K,ht,hk,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (t*(1+K)-r)
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    rw [((product_criterion r hr).1 (r+n) (by simp)).1]
    exact Or.inr ⟨t,K,ht,hk,by linarith,h⟩
  apply iUnion_subset
  intro n
  exact sub_obstruction hr (Or.inl ⟨r,le_rfl,rfl⟩) (Or.inl ⟨r+n,by simp,rfl⟩)

theorem finite_from (hr : 2 ≤ r) :
    {z | ∀ a b : ℝ, r ≤ a → r ≤ b → z ∈ Exact a * Exact b} =
      Exact r * {x | Liouville x} := by
  refine Subset.antisymm ?_ (fun _ hx a b ha hb =>
    least_pair hr (Or.inl ⟨a,ha,rfl⟩) (Or.inl ⟨b,hb,rfl⟩) hx)
  intro z hz
  by_contra h
  have he : z ∈ (Exact r * {x | Liouville x})ᶜ := h
  rw [ray_union hr] at he
  obtain ⟨n,hn⟩ := mem_iUnion.mp he
  exact hn (hz r (r+n) le_rfl (by simp))

theorem ray_mono (hr : 2 ≤ r) {s u : ℝ} (hs : r ≤ s) (hu : s ≤ u) :
    (Exact r * Exact s)ᶜ ⊆ (Exact r * Exact u)ᶜ := by
  rw [((product_criterion r hr).1 s hs).1,((product_criterion r hr).1 u (hs.trans hu)).1]
  apply union_subset_union_right
  rintro z ⟨t,K,ht,hk,h,hb⟩
  exact ⟨t,K,ht,hk,h.trans_le hu,hb⟩

theorem strict_bound (hr : 2 ≤ r) {s : ℝ} (hs : r ≤ s) :
    dimH ((Exact r * Exact s)ᶜ) < ENNReal.ofReal (2/r) := by
  obtain ⟨u,hu⟩ := exists_gt (max s (r*(r+1)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hu
  apply (dimH_mono (ray_mono hr hs h₁.le)).trans_lt
  rw [((product_criterion r hr).1 u (hs.trans h₁.le)).1]
  have hz : ({0} : Set ℝ) ⊆ Obstruction r u := by
    rw [singleton_subset_iff]
    exact ⟨r+1,1,by linarith,zero_lt_one,by nlinarith,zero_blocks zero_lt_one⟩
  rw [union_eq_self_of_subset_left hz]
  apply (obstruction_dim hr h₂).trans_lt
  have hp : 0 < r := by linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2/r)).mpr
    (Back.below_infinite hr h₂)

end Sumsets.MulGrid
