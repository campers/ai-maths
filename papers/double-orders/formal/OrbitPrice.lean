module

public import LocalCharge

@[expose] public section

open Finset
noncomputable section
namespace TorsionCount

variable {ι : Type*} [DecidableEq ι] {q : ι → ℕ}

abbrev UnitsFamily (q : ι → ℕ) := (i : ι) → UnitsAt (q i)

def proj (D : Subgroup (UnitsFamily q)) (i : ι) :=
  D.map (Pi.evalMonoidHom (fun j ↦ UnitsAt (q j)) i)

def axis (D : Subgroup (UnitsFamily q)) (i : ι) :=
  D.comap (MonoidHom.mulSingle (fun j ↦ UnitsAt (q j)) i)

lemma axis_le_proj (D : Subgroup (UnitsFamily q)) (i : ι) : axis D i ≤ proj D i := by
  intro u hu
  exact ⟨_, hu, Pi.mulSingle_eq_same (M := fun j ↦ UnitsAt (q j)) i u⟩

omit [DecidableEq ι] in
lemma mem_proj {D : Subgroup (UnitsFamily q)} (i : ι) {u : UnitsFamily q} (h : u ∈ D) :
    u i ∈ proj D i := ⟨u, h, rfl⟩

lemma gcd_prod_dvd (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) (h : ℕ)
    (s : Finset ι) : (∏ i ∈ s, h.gcd (q i)) ∣ h := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (Nat.gcd_dvd_left ..) ih
    apply Nat.coprime_prod_right_iff.mpr
    exact fun j hj ↦ Nat.Coprime.of_dvd (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
      (hc (by rintro rfl; contradiction))

lemma price_le_product (w : ι → ℕ) (hw : ∀ i, w i = 0 ∨ 2 ≤ w i)
    (s : Finset ι) : ∑ i ∈ s, w i ≤ ∏ i ∈ s, max 1 (w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    rcases hw i with he|he
    · simpa [he] using ih
    rw [max_eq_right (show 1 ≤ w i by omega)]
    by_cases h : ∀ j ∈ s, w j = 0
    · rw [sum_eq_zero h, add_zero]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun j _ ↦ by omega)
    push Not at h
    obtain ⟨j,hj,hn⟩ := h
    have hs : 2 ≤ ∑ k ∈ s, w k := ((hw j).resolve_left hn).trans
      (single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) hj)
    refine le_trans ?_ (Nat.mul_le_mul_left (w i) ih)
    nlinarith

variable [Fintype ι]

lemma isolate (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) {D : Subgroup (UnitsFamily q)}
    {u : UnitsFamily q} (hu : u ∈ D) (hp : ∀ j, u j ^ (q j) = 1) (i : ι) :
    u i ∈ axis D i := by
  have hco : (q i).Coprime (∏ j ∈ univ.erase i, q j) := by
    exact Nat.coprime_prod_right_iff.mpr fun j hj ↦ hc (ne_of_mem_erase hj).symm
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder hco 1 0
  have he : Pi.mulSingle i (u i) = u^k := by
    funext j
    rw [Pi.pow_apply]
    by_cases h : j = i
    · subst j
      rw [Pi.mulSingle_eq_same, pow_eq_pow_of_modEq hk (hp i), pow_one]
    have hj : q j ∣ ∏ t ∈ univ.erase i, q t := dvd_prod_of_mem q (mem_erase.mpr ⟨h,mem_univ _⟩)
    rw [Pi.mulSingle_eq_of_ne h, pow_eq_pow_of_modEq (hk'.of_dvd hj) (hp j), pow_zero]
  change Pi.mulSingle i (u i) ∈ D
  exact he.symm ▸ D.pow_mem hu k

variable [∀ i, NeZero (q i)]

omit [DecidableEq ι] [∀ i, NeZero (q i)] in
lemma family_card {α : Type*} (R : (i : ι) → Subgroup (UnitsAt (q i)))
    (g : α → UnitsFamily q) (hi : Function.Injective g) (hg : ∀ x i, g x i ∈ R i) :
    Nat.card α ≤ ∏ i, Nat.card (R i) := by
  rw [← Nat.card_pi (β := fun i ↦ R i)]
  exact Nat.card_le_card_of_injective (fun x i ↦ ⟨g x i, hg x i⟩)
    fun _ _ h ↦ hi (funext fun i ↦ congrArg Subtype.val (congrFun h i))

/-- Project onto coordinates that admit the stronger bound. The kernel can be
counted one coordinate at a time because its coordinate orders are coprime. -/
theorem subgroup_price (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) (h : ℕ)
    (w : ι → ℕ) (D : Subgroup (UnitsFamily q))
    (ha : ∀ i, Allows h (w i) (proj D i) (axis D i)) :
    (∏ i, max 1 (w i)) * Nat.card D ≤ Nat.card (UnitsFamily q) * ∏ i, h.gcd (q i) := by
  classical
  let good (i : ι) := max 1 (w i) * Nat.card (proj D i) ≤ (q i).totient * h.gcd (q i)
  let R (i : ι) := if good i then proj D i else ⊥
  let K (i : ι) := if good i then ⊥ else axis D i
  let f : D →* UnitsFamily q := {
    toFun x i := if good i then x.val i else 1
    map_one' := by ext i; simp
    map_mul' x y := by funext i; by_cases he : good i <;> simp [he] }
  have hr : Nat.card f.range ≤ ∏ i, Nat.card (R i) := by
    apply family_card R Subtype.val Subtype.val_injective
    rintro ⟨_, x, rfl⟩ i
    change (if good i then x.val i else 1) ∈ R i
    by_cases he : good i
    · simpa only [R, ite_eq_left he] using mem_proj i x.property
    simp [R, he]
  have hk : Nat.card f.ker ≤ ∏ i, Nat.card (K i) := by
    apply family_card K (fun x ↦ x.val.val) (Subtype.val_injective.comp Subtype.val_injective)
    intro x i
    have ht (j : ι) (he : good j) : x.val.val j = 1 := by
      have hex : f x.val = 1 := x.property
      have hj : (if good j then x.val.val j else 1) = 1 := congrFun hex j
      rwa [ite_eq_left he] at hj
    by_cases he : good i
    · simp [K, he, ht i he]
    simp only [K, ite_eq_right he]
    apply isolate hc x.val.property
    intro j
    by_cases hj : good j
    · rw [ht j hj, one_pow]
    exact ((ha j).resolve_left hj).1 _ (mem_proj j x.val.property)
  rw [← Subgroup.card_ker_mul_card_range f]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hr)).trans ?_
  unfold UnitsFamily
  rw [Nat.card_pi, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod
  intro i _
  rw [Nat.card_eq_fintype_card (α := UnitsAt (q i)), ZMod.card_units_eq_totient]
  by_cases he : good i
  · simpa only [K,R,ite_eq_left he, Subgroup.card_bot, one_mul] using he
  simpa only [K,R,ite_eq_right he, Subgroup.card_bot, mul_one] using ((ha i).resolve_left he).2

theorem orbit_price (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) {h : ℕ} (hh : 0 < h)
    (w : ι → ℕ) (D : Subgroup (UnitsFamily q)) (hw : ∀ i, w i = 0 ∨ 2 ≤ w i)
    (ha : ∀ i, Allows h (w i) (proj D i) (axis D i)) :
    ∑ i, w i ≤ h * D.index := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := D))
  rw [mul_assoc, D.index_mul_card, mul_comm h]
  exact (Nat.mul_le_mul_right _ (price_le_product w hw univ)).trans
    ((subgroup_price hc h w D ha).trans
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd hh (gcd_prod_dvd hc h univ))))

end TorsionCount
