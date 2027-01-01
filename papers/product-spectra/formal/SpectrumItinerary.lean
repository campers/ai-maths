module

public import SpectrumFormula

/-! Concatenate finite paths, each of positive length. Every marked state occurs in the limit path. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Path
open Relation

variable {X : Type*} {R : X → X → Prop} {s t u : X}

@[expose] def Move (R : X → X → Prop) (s t : X) :=
  ∃ v, ReflTransGen R s v ∧ R v t

theorem Move.head (a : R s t) (b : Move R t u) : Move R s u := by
  obtain ⟨v,hv,hu⟩ := b
  exact ⟨v,hv.head a,hu⟩

structure Prefix (R : X → X → Prop) where
  n : ℕ
  seq : ℕ → X
  valid : ∀ i < n, R (seq i) (seq (i+1))

namespace Prefix
variable {F G H : Prefix R}

def last (F : Prefix R) := F.seq F.n

def Grows (F G : Prefix R) := F.n ≤ G.n ∧ ∀ i ≤ F.n, G.seq i = F.seq i

theorem Grows.trans (h : F.Grows G) (h' : G.Grows H) : F.Grows H :=
  ⟨h.1.trans h'.1,fun i hi => (h'.2 i (hi.trans h.1)).trans (h.2 i hi)⟩

theorem append (h : R F.last t) : ∃ G : Prefix R, F.Grows G ∧ F.n < G.n ∧ G.last = t := by
  let g i := if i ≤ F.n then F.seq i else t
  have hv (i) (hi : i < F.n+1) : R (g i) (g (i+1)) := by
    rw [show g i = _ from ite_eq_left (show i ≤ F.n by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|rfl
    · rw [show g (i+1) = _ from ite_eq_left (show i+1 ≤ F.n by omega)]
      exact F.valid i hh
    rw [show g (F.n+1) = _ from ite_eq_right (Nat.not_succ_le_self _)]
    exact h
  exact ⟨⟨F.n+1,g,hv⟩,⟨Nat.le_succ _,fun i hi => ite_eq_left hi⟩,Nat.lt_succ_self _,
    ite_eq_right (Nat.not_succ_le_self _)⟩

theorem extend (h : ReflTransGen R F.last t) :
    ∃ G : Prefix R, F.Grows G ∧ G.last = t := by
  induction h with
  | refl => exact ⟨F,⟨le_rfl,fun _ _ => rfl⟩,rfl⟩
  | tail _ he ih =>
    obtain ⟨G,hg,rfl⟩ := ih
    obtain ⟨H,hh,_,h₁⟩ := append he
    exact ⟨H,hg.trans hh,h₁⟩

theorem advance (h : Move R F.last t) :
    ∃ G : Prefix R, F.Grows G ∧ F.n < G.n ∧ G.last = t := by
  obtain ⟨v,hv,ht⟩ := h
  obtain ⟨G,hg,he⟩ := extend hv
  obtain ⟨H,hh,h₁,h₂⟩ := append (F:=G) (t:=t) (by rwa [he])
  exact ⟨H,hg.trans hh,hg.1.trans_lt h₁,h₂⟩

end Prefix

theorem itinerary (P : ℕ → X → Prop) (hs : P 0 s)
    (h : ∀ n v, P n v → ∃ u, Move R v u ∧ P (n+1) u) :
    ∃ f : ℕ → X, f 0 = s ∧ (∀ i, R (f i) (f (i+1))) ∧
      ∀ k, ∃ j ≥ k, P k (f j) := by
  let V (k) := {F : Prefix R // P k F.last}
  let a : V 0 := ⟨⟨0,fun _ => s,by simp⟩,hs⟩
  have he (k) (F : V k) : ∃ G : V (k+1), F.val.Grows G.val ∧ F.val.n < G.val.n := by
    obtain ⟨u,hm,hu⟩ := h _ _ F.prop
    obtain ⟨G,hg,hg',hh⟩ := Prefix.advance hm
    exact ⟨⟨G,hh.symm ▸ hu⟩,hg,hg'⟩
  choose step hstep using he
  let p : ∀ k, V k := Nat.rec a step
  let q (k) : Prefix R := (p k).val
  have hm : StrictMono fun k => (q k).n := strictMono_nat_of_lt_succ fun k => (hstep k (p k)).2
  have hg (k j) (hle : k ≤ j) : (q k).Grows (q j) := by
    induction j, hle using Nat.le_induction with
    | base => exact ⟨le_rfl,fun _ _ => rfl⟩
    | succ j _ ih => exact ih.trans (hstep j (p j)).1
  let f i := (q i).seq i
  have hf (k i) (hi : i ≤ (q k).n) : f i = (q k).seq i := by
    rcases le_total k i with hle|hle
    · exact (hg k i hle).2 i hi
    exact ((hg i k hle).2 i (hm.id_le i)).symm
  refine ⟨f,rfl,?_,?_⟩
  · intro i
    have hh : i+1 ≤ (q (i+1)).n := hm.id_le _
    rw [hf (i+1) i (by omega),hf (i+1) (i+1) hh]
    exact (q (i+1)).valid i hh
  intro k
  exact ⟨(q k).n,hm.id_le _,by rw [hf k _ le_rfl]; exact (p k).prop⟩

end Sumsets.Spectra.Path
