module

public import RationalForms

/-! One projection step for a conjunction of weak affine inequalities. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

abbrev Row := List Form

namespace Row

def holds (S : Row) (v : List ℝ) : Prop :=
  ∀ f ∈ S, 0 ≤ f.atPoint v

def fixed (S : Row) : Row :=
  (S.filter fun f => f.head == 0).map Form.tail

def bound (f : Form) : Form := f.tail.scale (-1/f.head)

def lower (S : Row) : Row :=
  (S.filter fun f => decide (0 < f.head)).map bound

def upper (S : Row) : Row :=
  (S.filter fun f => decide (f.head < 0)).map bound

def project (S : Row) : Row :=
  fixed S ++ (upper S).flatMap fun u => (lower S).map (fun l => u.sub l)

variable (S : Row) (x : ℝ) (v : List ℝ)

@[simp] theorem bound_val (f : Form) :
    (bound f).atPoint v = -f.tail.atPoint v / f.head := by
  simp [bound,div_eq_mul_inv]
  ring

theorem split :
    holds S (x::v) ↔ holds (fixed S) v ∧
      (∀ l ∈ lower S, l.atPoint v ≤ x) ∧ ∀ u ∈ upper S, x ≤ u.atPoint v := by
  simp only [holds,fixed,lower,upper,List.forall_mem_map,List.mem_filter,beq_iff_eq,
    decide_eq_true_eq,and_imp,bound_val]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro f hf h0
      simpa only [Form.expand,h0,Rat.cast_zero,zero_mul,zero_add] using h f hf
    · intro f hf hp
      rw [div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < f.head)]
      linarith only [show 0 ≤ (f.head:ℝ)*x + f.tail.atPoint v by
        simpa only [Form.expand] using h f hf]
    · intro f hf hp
      rw [le_div_iff_of_neg (by exact_mod_cast hp : (f.head:ℝ) < 0)]
      linarith only [show 0 ≤ (f.head:ℝ)*x + f.tail.atPoint v by
        simpa only [Form.expand] using h f hf]
  rintro ⟨hz,hl,hu⟩ f hf
  rw [Form.expand]
  rcases lt_trichotomy f.head 0 with hn|he|hp
  · have hx := hu f hf hn
    rw [le_div_iff_of_neg (by exact_mod_cast hn : (f.head:ℝ) < 0)] at hx
    linarith only [hx]
  · simp [he,hz f hf he]
  · have hx := hl f hf hp
    rw [div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < f.head)] at hx
    linarith only [hx]

theorem between (L U : Row) (h : ∀ u ∈ U, ∀ l ∈ L, l.atPoint v ≤ u.atPoint v) :
    ∃ y : ℝ, (∀ l ∈ L, l.atPoint v ≤ y) ∧ ∀ u ∈ U, y ≤ u.atPoint v := by
  induction L with
  | nil =>
    have aux (A : Row) : ∃ y : ℝ, ∀ a ∈ A, y ≤ a.atPoint v := by
      induction A with
      | nil => exact ⟨0,by simp⟩
      | cons g fs ih =>
        obtain ⟨y,hy⟩ := ih
        refine ⟨min (g.atPoint v) y,?_⟩
        simp only [List.forall_mem_cons]
        exact ⟨min_le_left _ _,fun a ha => (min_le_right _ _).trans (hy a ha)⟩
    obtain ⟨y,hy⟩ := aux U
    exact ⟨y,by simp,hy⟩
  | cons g fs ih =>
    obtain ⟨y,hy,hU⟩ := ih (fun u hu l hl => h u hu l (List.mem_cons_of_mem _ hl))
    refine ⟨max (g.atPoint v) y,?_,fun u hu =>
      max_le (h u hu g List.mem_cons_self) (hU u hu)⟩
    simp only [List.forall_mem_cons]
    exact ⟨le_max_left _ _,fun a ha => (hy a ha).trans (le_max_right _ _)⟩

theorem projection :
    holds (project S) v ↔ ∃ x : ℝ, holds S (x::v) := by
  simp only [project,holds,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map,Form.sub_val,sub_nonneg]
  constructor
  · rintro ⟨hz,h⟩
    obtain ⟨y,hl,hu⟩ := between v (lower S) (upper S) h
    exact ⟨y,(split S y v).mpr ⟨hz,hl,hu⟩⟩
  rintro ⟨y,h⟩
  obtain ⟨hz,hl,hu⟩ := (split S y v).mp h
  exact ⟨hz,fun u h₁ l h₂ => (hl l h₂).trans (hu u h₁)⟩

end Row

end Sumsets.Spectra.Decide
