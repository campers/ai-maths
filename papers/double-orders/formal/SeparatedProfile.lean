module

public import OrbitSum
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

/-!
# Separating a subgroup of a product of unit groups

Filter a subgroup by its tame characters, one coordinate at a time, then
count the jointly principal kernel by its supported subgroups. A single
ordering works for the entire subgroup lattice. This lets us use the same
costs at all point stabilizers.
-/

open Finset
noncomputable section
namespace TorsionCount

lemma kernel_image_card {G L : Type*} [Group G] [Group L]
    (D : Subgroup G) (f : G →* L) :
    Nat.card (D ⊓ f.ker : Subgroup G) * Nat.card (D.map f) = Nat.card D := by
  have h : (f.comp D.subtype).ker.map D.subtype = D ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property, hy⟩
    exact fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  rw [← h, Subgroup.card_subtype]
  have he := Subgroup.card_ker_mul_card_range (f.comp D.subtype)
  rwa [MonoidHom.range_comp, Subgroup.range_subtype] at he

variable {ι : Type*} [LinearOrder ι] {q : ι → ℕ}

/-- Raising to the order of the prime power kills the principal subgroup. -/
def tame (q : ι → ℕ) (i : ι) : UnitsFamily q →* UnitsAt (q i) :=
  (powMonoidHom (q i)).comp (Pi.evalMonoidHom (fun j ↦ UnitsAt (q j)) i)

def afterTame (D : Subgroup (UnitsFamily q)) (s : Finset ι) :
    Subgroup (UnitsFamily q) where
  carrier := {x | x ∈ D ∧ ∀ i ∈ s, x i ^ q i = 1}
  one_mem' := ⟨D.one_mem, fun i _ ↦ one_pow _⟩
  inv_mem' := fun {x} hx ↦ ⟨D.inv_mem hx.1, fun i hi ↦ by
    rw [Pi.inv_apply, inv_pow, hx.2 i hi, inv_one]⟩
  mul_mem' := fun {x y} hx hy ↦ ⟨D.mul_mem hx.1 hy.1, fun i hi ↦ by
    rw [Pi.mul_apply, mul_pow, hx.2 i hi, hy.2 i hi, one_mul]⟩

def supported (D : Subgroup (UnitsFamily q)) (i : ι) :=
  axis D i ⊓ (powMonoidHom (q i) : UnitsAt (q i) →* UnitsAt (q i)).ker

variable [Fintype ι] [∀ i, NeZero (q i)]

def quotientAt (D : Subgroup (UnitsFamily q)) (i : ι) :=
  (afterTame D (univ.filter fun j ↦ j < i)).map (tame q i)

/-- The local size in the separated product. -/
def profile (D : Subgroup (UnitsFamily q)) (i : ι) :=
  Nat.card (supported D i) * Nat.card (quotientAt D i)

omit [∀ i, NeZero (q i)] in
lemma profile_pos (D : Subgroup (UnitsFamily q)) (i : ι) : 0 < profile D i :=
  Nat.mul_pos Nat.card_pos Nat.card_pos

omit [∀ i, NeZero (q i)] in
lemma profile_dvd_of_le {D W : Subgroup (UnitsFamily q)} (hle : D ≤ W)
    (i : ι) : profile D i ∣ profile W i := by
  refine Nat.mul_dvd_mul (Subgroup.card_dvd_of_le ?_) (Subgroup.card_dvd_of_le ?_)
  · exact fun _ h ↦ ⟨hle h.1, h.2⟩
  · exact Subgroup.map_mono (fun _ hx ↦ ⟨hle hx.1, hx.2⟩)

omit [∀ i, NeZero (q i)] in
lemma profile_dvd_proj (D : Subgroup (UnitsFamily q)) (i : ι) :
    profile D i ∣ Nat.card (proj D i) := by
  let f : UnitsAt (q i) →* UnitsAt (q i) := powMonoidHom (q i)
  rw [← kernel_image_card (proj D i) f]
  refine Nat.mul_dvd_mul (Subgroup.card_dvd_of_le ?_) (Subgroup.card_dvd_of_le ?_)
  · exact inf_le_inf (axis_le_proj D i) le_rfl
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u i, mem_proj i hu.1, rfl⟩

lemma profile_dvd (D : Subgroup (UnitsFamily q)) (i : ι) :
    profile D i ∣ (q i).totient := by
  have h := (profile_dvd_proj D i).trans (proj D i).card_subgroup_dvd_card
  rwa [Nat.card_eq_fintype_card (α := UnitsAt (q i)), ZMod.card_units_eq_totient] at h

omit [∀ i, NeZero (q i)] in
lemma profile_of_principal (D : Subgroup (UnitsFamily q)) (i : ι)
    (hw : ∀ u ∈ proj D i, u ^ q i = 1) : profile D i = Nat.card (axis D i) := by
  have he : quotientAt D i = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact hw _ (mem_proj i hu.1)
  have hs : supported D i = axis D i :=
    inf_eq_left.mpr fun u hu ↦ hw _ (axis_le_proj D i hu)
  rw [profile, he, hs, Subgroup.card_bot, mul_one]

omit [∀ i, NeZero (q i)] in
lemma quotientAt_prod (D : Subgroup (UnitsFamily q)) (s : Finset ι)
    (hs : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
    Nat.card (afterTame D s) * ∏ i ∈ s, Nat.card (quotientAt D i) = Nat.card D := by
  induction s using Finset.induction_on_max with
  | empty =>
    have h : afterTame D ∅ = D := by
      ext x
      change (_ ∧ ∀ i ∈ (∅ : Finset ι), _) ↔ _
      simp
    rw [h, prod_empty, mul_one]
  | insert i s hi ih =>
    have hn : i ∉ s := fun h ↦ lt_irrefl i (hi i h)
    have he : univ.filter (fun j ↦ j < i) = s := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hj ↦ (mem_insert.mp (hs i (mem_insert_self ..) j hj)).resolve_left hj.ne,
        hi j⟩
    have hs' : ∀ j ∈ s, ∀ k, k < j → k ∈ s := by
      intro j hj k hk
      exact (mem_insert.mp (hs j (mem_insert_of_mem hj) k hk)).resolve_left
        (hk.trans (hi j hj)).ne
    have ha : afterTame D (insert i s) = afterTame D s ⊓ (tame q i).ker := by
      ext u
      change (u ∈ D ∧ ∀ j ∈ insert i s, u j ^ q j = 1) ↔
        (u ∈ D ∧ ∀ j ∈ s, u j ^ q j = 1) ∧ u i ^ q i = 1
      simp only [forall_mem_insert]
      tauto
    have step : Nat.card (afterTame D (insert i s)) * Nat.card (quotientAt D i) =
        Nat.card (afterTame D s) := by
      rw [ha, quotientAt, he]
      exact kernel_image_card _ _
    rw [prod_insert hn, ← mul_assoc, step, ih hs']

omit [∀ i, NeZero (q i)] in
lemma supported_prod (D : Subgroup (UnitsFamily q))
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) :
    ∏ i, Nat.card (supported D i) = Nat.card (afterTame D univ) := by
  rw [← Nat.card_pi (β := fun i ↦ supported D i)]
  let e : ((i : ι) → supported D i) ≃ afterTame D univ :=
    { toFun := fun f ↦ ⟨fun i ↦ (f i).val, by
        refine ⟨?_, fun i _ ↦ (f i).property.2⟩
        rw [← univ_prod_mulSingle (fun i ↦ (f i).val)]
        exact D.prod_mem fun i _ ↦ (f i).property.1⟩
      invFun := fun x i ↦ ⟨x.val i,
        isolate hc x.property.1 (fun j ↦ x.property.2 j (mem_univ _)) i,
        x.property.2 i (mem_univ _)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr e

omit [∀ i, NeZero (q i)] in
theorem profile_prod (D : Subgroup (UnitsFamily q))
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) :
    ∏ i, profile D i = Nat.card D := by
  simp only [profile, prod_mul_distrib, supported_prod D hc]
  exact quotientAt_prod D univ (fun _ _ _ _ ↦ mem_univ _)

end TorsionCount
