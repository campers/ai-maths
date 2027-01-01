module

public import SpectrumFiniteQuestion
public import SpectrumCounts

/-! At fixed length each step needs just two real numbers. The values outside the prescribed rows play no part. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Finite
open Sumsets.Spectra.Many

variable {D : Data} {d c j : ℝ} {P Q R : Entry} {K : Entry → Prop} {m n : ℕ}


/-- Equality on the finite set of inspected rows. -/
structure Same (D : Data) (P Q : Entry) : Prop where
  time : P.p = Q.p
  cost : P.J = Q.J
  height : ∀ i ∈ D.I, P.V i = Q.V i

theorem Same.symm (h : Same D P Q) : Same D Q P :=
  ⟨h.time.symm,h.cost.symm,fun i hi => (h.height i hi).symm⟩

theorem Same.next (h : Same D P Q) (b t : ℝ) :
    Same D (advance P b t) (advance Q b t) := by
  refine ⟨rfl,by simp only [advance,h.cost,h.time],?_⟩
  intro i hi
  simp only [advance,h.height i hi,h.time]

theorem Same.floors (h : Same D P Q) (hp : P.floors D) : Q.floors D := by
  intro i hi
  rw [← h.height i hi,← h.time]
  exact hp i hi

theorem Same.allowed {b t : ℝ} (h : Same D P Q) (hp : allow D d c P b t) :
    allow D d c Q b t := by
  have hf := h.floors hp.2.2.2.2.2.1
  unfold allow
  rw [← h.time,← h.cost]
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hf,hp.2.2.2.2.2.2⟩

@[expose] def respects (D : Data) (K : Entry → Prop) :=
  ∀ ⦃P Q⦄, Same D P Q → K P → K Q

theorem extend {d c : ℝ} (hk : respects D K) :
    respects D (fun R => ∃ b t : ℝ, allow D d c R b t ∧ K (advance R b t)) := by
  rintro P Q h ⟨b,t,hb,ht⟩
  exact ⟨b,t,h.allowed hb,hk (h.next b t) ht⟩

theorem walk_respects (hk : respects D K) (m : ℕ) :
    respects D (fun P => walk D d c P m K) := by
  induction m generalizing K with
  | zero => simpa only [walk] using hk
  | succ k ih =>
    simp only [walk]
    exact ih (extend hk)

theorem walk_iff (m : ℕ) (hk : respects D K) :
    walk D d c P m K ↔ ∃ Q, Chain D d c m P Q ∧ K Q := by
  induction m generalizing K with
  | zero =>
    rw [walk]
    constructor
    · exact fun hp => ⟨P,.nil _,hp⟩
    rintro ⟨_,h,hq⟩
    cases h
    exact hq
  | succ m ih =>
    rw [walk,ih (extend hk)]
    constructor
    · rintro ⟨R,hr,b,t,⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩,ht⟩
      exact ⟨advance R b t,hr.snoc ⟨b,h₁,h₂,h₄,h₅,h₃,h₆,h₇,rfl,fun _ _ => rfl⟩,ht⟩
    rintro ⟨Q,h,hq⟩
    cases h with
    | @snoc _ _ R _ hr hs =>
      obtain ⟨b,h₁,h₂,h₄,h₅,h₃,h₆,h₇,hc,hv⟩ := hs
      exact ⟨R,hr,b,Q.p,⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩,hk (P:=Q) ⟨rfl,hc,hv⟩ hq⟩

end Sumsets.Spectra.Finite
