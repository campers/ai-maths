module

public import SpectrumZeros
public import SpectrumCompact

/-! Every row and the ordinary exponent are revisited arbitrarily late. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w l u : ℝ} {s q r : State}

namespace Flow
open Data Relation

theorem enumerate (D : Data) : ∃ f : ℕ → Option D.I,
    ∀ i, ∀ k : ℕ, ∃ n ≥ k, f n = i := by
  let : Countable D.I := D.finite.countable
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Option D.I)
  refine ⟨fun n => Function.invFun e (Nat.unpair n).1,fun i k =>
    ⟨Nat.pair (e i) k,Nat.right_le_pair _ _,?_⟩⟩
  simp only [Nat.unpair_pair]
  exact Function.leftInverse_invFun he i

def request (D : Data) (e : ℝ) (s : State) : Option D.I → Prop
  | none => s.T = D.W
  | some j => s.U j ≤ D.a j+e

theorem accomplish (B : Budget D d v) (h : Can D d v s) (e : ℝ) (he : 0 < e)
    (i : Option D.I) :
    ∃ q, Path.Move (Hop D d v) s q ∧ Can D d v q ∧ request D e q i := by
  obtain ⟨r,hr,hh⟩ := h
  obtain ⟨p,⟨u,hu,hp⟩,hv⟩ := return_to_base B (hh.ready B.test.1.1)
  have hm : Path.Move (Hop D d v) s p := ⟨u,ReflTransGen.trans hr hu,hp⟩
  cases i with
  | none => exact ⟨p,hm,⟨p,.refl,hv⟩,hv.last⟩
  | some j =>
    obtain ⟨q,hq,_,hh,hc⟩ := visit B hv j.prop he
    exact ⟨q,join hm hq,hc,hh⟩

theorem schedule (B : Budget D d v) :
    ∃ g : ℕ → State, (∀ k, Hop D d v (g k) (g (k+1))) ∧
      (∀ k : ℕ, ∃ n ≥ k, (g n).T = D.W) ∧
      ∀ j ∈ D.I, ∀ e > D.a j, ∀ k : ℕ, ∃ n ≥ k, (g n).U j < e := by
  obtain ⟨f,hf⟩ := enumerate D
  let P (k : ℕ) (s : State) := Can D d v s ∧ request D (Centre.tol k) s (f k)
  obtain ⟨s,h⟩ := start B
  obtain ⟨p,_,hp,hq⟩ := accomplish B (show Can D d v s from ⟨s,.refl,h⟩)
    _ (Centre.tp 0) (f 0)
  obtain ⟨g,_,hg,hv⟩ := Path.itinerary (R:=Hop D d v) P (s:=p) ⟨hp,hq⟩
    (fun n _ hh => accomplish B hh.1 _ (Centre.tp (n+1)) (f (n+1)))
  refine ⟨g,hg,?_,?_⟩
  · intro k
    obtain ⟨m,hm,he⟩ := hf none k
    obtain ⟨n,hn,_,hr⟩ := hv m
    rw [he] at hr
    exact ⟨n,hm.trans hn,hr⟩
  intro j hj e he k
  have ht : Tendsto Centre.tol atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  obtain ⟨r,hr⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (sub_pos.mpr he)))
  obtain ⟨m,hm,hh⟩ := hf (some ⟨j,hj⟩) (max k r)
  obtain ⟨n,hn,_,ha⟩ := hv m
  rw [hh] at ha
  have hc : (g n).U j ≤ D.a j+Centre.tol m := ha
  exact ⟨n,((le_max_left _ _).trans hm).trans hn,by
    linarith only [hc,hr m ((le_max_right _ _).trans hm)]⟩

end Flow
end Sumsets.Spectra.Many
