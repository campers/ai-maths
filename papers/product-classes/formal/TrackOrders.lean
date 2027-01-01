module

public import SieveIteration
public import BlockMatching

/-! A point in the intersection has the two prescribed exponents. -/

public section
noncomputable section
open Set Filter
open scoped Pointwise Topology
namespace Sumsets.Sieve

variable {A s : ℕ → ℝ} {x z r v : ℝ}

theorem straddle (h₀ : 1 ≤ A 0) (h : ∀ n, A n + 1 ≤ A (n+1))
    {N : ℕ} {b : ℝ} (hb : A N ≤ b) :
    ∃ n ≥ N, A n ≤ b ∧ b ≤ A (n+1) := by
  have hm : Monotone A := monotone_nat_of_le_succ fun n => by linarith [h n]
  have hg : ∀ n : ℕ, (n:ℝ) ≤ A n := by
    intro n
    induction n with
    | zero => push_cast; linarith
    | succ n ih => push_cast; linarith [h n]
  have he : ∃ n, b < A (n+1) := by
    obtain ⟨n,hn⟩ := exists_nat_gt b
    exact ⟨n,hn.trans_le ((hg n).trans (hm (Nat.le_succ n)))⟩
  have h₁ := Nat.find_spec he
  refine ⟨Nat.find he,?_,?_,h₁.le⟩
  · by_contra! hi
    exact h₁.not_ge ((hm hi).trans hb)
  · by_contra! hl
    have hu : Nat.find he ≤ Nat.find he - 1 :=
      Nat.find_min' he (hl.trans_le (hm (by omega)))
    have h' := hm (show Nat.find he ≤ N by omega)
    exact hl.not_ge (h'.trans hb)

theorem Track.irrational (hx : Track x s) : Irrational x := by
  rintro ⟨q,hq⟩
  obtain ⟨A,h₀,hm,hA⟩ := hx
  obtain ⟨k,hk⟩ := exists_nat_gt (A 0)
  have hk' := (zero_lt_one.trans_le h₀).trans hk
  have hq' : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hb : A 0 ≤ ((k*q.den : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hk.le.trans (le_mul_of_one_le_right hk'.le hq')
  obtain ⟨n,_,hl,hu⟩ := straddle h₀ hm hb
  have he := (hA n).1 _ (q.num*k) hl hu
  have hid : ((q.num*k : ℤ) : ℝ) / ((k*q.den : ℕ) : ℝ) = x := by
    rw [← hq,Rat.cast_def]
    have hq₀ := zero_lt_one.trans_le hq'
    push_cast
    field_simp
  rw [hid,sub_self,abs_zero] at he
  exact he.not_ge (by positivity)

theorem Track.order (hx : Track x s) (hv : ∀ᶠ n in atTop, v ≤ s n-eps n) : v ∈ Orders x := by
  have hi := hx.irrational
  obtain ⟨A,_,_,h⟩ := hx
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,hv'⟩ := ((eventually_ge_atTop N).and hv).exists
  obtain ⟨p,m,hp,hp',he⟩ := (h n).2
  have hg : 1 < (p:ℝ) := by exact_mod_cast hp'
  refine ⟨p,hn.trans hp,m,?_,he.trans_le (one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hg.le hv'))⟩
  simpa only [Int.cast_natCast] using hi.ne_rational m (↑p)

theorem Track.finite (hx : Track x (fun _ => r)) : x ∈ W r := by
  have ht : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨hx.irrational,?_,?_⟩
  · intro v hv
    by_contra! hg
    obtain ⟨A,h₀,hm,h⟩ := hx
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (sub_pos.mpr hg)))
    obtain ⟨b,hb,a,_,he⟩ := frequently_atTop.mp hv ⌈A N⌉₊
    have hb' := (Nat.le_ceil (A N)).trans (by exact_mod_cast hb : (⌈A N⌉₊:ℝ) ≤ b)
    obtain ⟨n,hn,hl,hu⟩ := straddle h₀ hm hb'
    have hg' : 1 ≤ (b:ℝ) := h₀.trans ((monotone_nat_of_le_succ
      (f := A) (fun i => by linarith [hm i]) (Nat.zero_le N)).trans hb')
    have h₁ := hN n hn
    exact ((h n).1 b a hl hu).not_ge (he.le.trans (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hg' (by dsimp; linarith))))
  · intro v hv
    by_contra! hg
    obtain ⟨w,hw,hw'⟩ := exists_between hg
    exact hw.not_ge (hv (hx.order ((ht.eventually (gt_mem_nhds (sub_pos.mpr hw'))).mono
      (fun n hn => by linarith))))

theorem Track.infinite (hx : Track x s) (hs : Tendsto s atTop atTop) : Liouville x := by
  apply (Set.ext_iff.mp unbounded_orders x).mpr
  rintro ⟨v,hv⟩
  have h : v+1 ∈ Orders x := by
    apply hx.order
    filter_upwards [hs.eventually (eventually_ge_atTop (v+2))] with n hn
    linarith only [eps_le n,hn]
  exact (lt_add_one v).not_ge (hv h)

theorem represent (hr : 2 ≤ r) {u : ℝ} (hu : r ≤ u) (h : z ∉ Obstruction r u) :
    z ∈ W r + W u := by
  obtain ⟨x,hx,hy⟩ := tracks (s := fun _ => u) hr (fun _ => hu)
    (fun _ _ _ => le_rfl) (fun _ => h)
  exact Set.mem_add.mpr ⟨z-x,hy.finite,x,hx.finite,sub_add_cancel z x⟩

theorem represent_inf (hr : 2 ≤ r) (h : z ∉ ObstructionInf r) :
    z ∈ W r + {x | Liouville x} := by
  let u := fun n : ℕ => r+n
  have hu : ∀ n, r ≤ u n := fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hm : Monotone u := fun _ _ h => add_le_add le_rfl (Nat.cast_le.mpr h)
  have ht : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ u n from le_add_of_nonneg_left (by linarith)) tendsto_natCast_atTop_atTop
  have hh : ∀ n, z ∉ Obstruction r (u n) := by
    rintro n ⟨t,K,h₁,h₂,_,h₃⟩
    exact h ⟨t,K,h₁,h₂,h₃⟩
  obtain ⟨x,hx,hy⟩ := tracks hr hu hm hh
  exact Set.mem_add.mpr ⟨z-x,hy.finite,x,hx.infinite ht,sub_add_cancel z x⟩

end Sumsets.Sieve
