module

public import RationalDecision

/-! Translate rational data to real prescriptions, including infeasible ones. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Set Many

def points (I : List ℚ) := {x : ℝ | x ∈ I.map (fun i : ℚ => (i : ℝ))}

noncomputable def values (a : ℚ → ℚ) : ℝ → ℝ :=
  Function.extend (fun q : ℚ => (q:ℝ)) (fun q => (a q : ℝ)) (fun _ => 0)

variable {W x d : ℚ} {I : List ℚ} {a : ℚ → ℚ}

@[simp] theorem values_rat (a : ℚ → ℚ) (x : ℚ) : values a x = (a x:ℝ) :=
  Function.Injective.extend_apply (f:=fun q : ℚ => (q : ℝ)) Rat.cast_injective _ _ x

theorem points_mem {z : ℝ} : z ∈ points I ↔ ∃ i ∈ I, (i:ℝ) = z := by
  simp only [points,mem_ofPred_eq,List.mem_map]

theorem forall_points {p : ℝ → Prop} :
    (∀ z ∈ points I, p z) ↔ ∀ i ∈ I, p i := by
  refine ⟨fun h i hi => h _ (points_mem.mpr ⟨i,hi,rfl⟩),?_⟩
  intro h z hz
  obtain ⟨i,hi,rfl⟩ := points_mem.mp hz
  exact h i hi

theorem points_finite (I : List ℚ) : (points I).Finite :=
  (I.map (fun q : ℚ => (q : ℝ))).finite_toSet

theorem slice_eq (W : ℚ) (I : List ℚ) (a : ℚ → ℚ) :
    slice W I a = levels W (points I) (values a) := by
  ext z
  simp only [slice,levels,mem_ofPred_eq,forall_points,values_rat]

def caps (W : ℝ) (J : Set ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ i ∈ J, i < W ∧ 0 ≤ b i ∧ b i ≤ (W-i)/W

def pairs (W : ℝ) (J : Set ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i < j →
    (1-b j)/j ≤ (1-b i)/i ∧ b j/(W-j) ≤ b i/(W-i)

theorem valid_iff (hx : x ∈ I) :
    valid W I a x ↔ First W (points I) (values a) x ∧
      caps W (points I) (values a) ∧ pairs W (points I) (values a) := by
  have hm : (x : ℝ) ∈ points I := points_mem.mpr ⟨x,hx,rfl⟩
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,First,caps,pairs,hm,
    true_and,forall_points,values_rat]
  norm_cast
  tauto

theorem answer_iff (hd : 0 ≤ d) :
    answer W I a d ↔ Finite.accepts W (points I) (values a) d := by
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd
  simp only [answer,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq,Finite.accepts]
  refine or_congr ?_ ?_
  · simp only [forall_points,values_rat]
    norm_cast
  constructor
  · rintro ⟨x,hx,hv,ht⟩
    obtain ⟨hx',hc,hp⟩ := (valid_iff hx).mp hv
    let D : Data := ⟨W,points I,values a,x,points_finite I,hx',hc,hp⟩
    have h : Matches ⟨W,I,a,x⟩ D :=
      ⟨rfl,rfl,hx,fun i hi => points_mem.mpr ⟨i,hi,rfl⟩,
        fun _ hi => points_mem.mp hi,fun i _ => (values_rat a i).symm⟩
    exact ⟨_,_,hx',hc,hp,Finite.bounded_iff.mpr ((h.test hd').mp ht)⟩
  rintro ⟨z,hf,hz,hc,hp,ht⟩
  obtain ⟨x,hx,rfl⟩ := points_mem.mp hz.1
  let D : Data := ⟨W,points I,values a,x,hf,hz,hc,hp⟩
  have h : Matches ⟨W,I,a,x⟩ D :=
    ⟨rfl,rfl,hx,fun i hi => points_mem.mpr ⟨i,hi,rfl⟩,
      fun _ hi => points_mem.mp hi,fun i _ => (values_rat a i).symm⟩
  exact ⟨x,hx,(valid_iff hx).mpr ⟨hz,hc,hp⟩,(h.test hd').mpr (Finite.bounded_iff.mp ht)⟩

end Sumsets.Spectra.Decide
