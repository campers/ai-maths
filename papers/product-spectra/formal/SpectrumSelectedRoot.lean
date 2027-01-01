module

public import SpectrumTransportZ

/-! The selected real root of (25), including a strictly positive, bounded index on the transition branch. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N m : ℕ} {a b r c : ℚ} {s : ℝ}

open Polynomial

/-- All the information about the selected itinerary used in the arithmetic argument. -/
structure Root (N m : ℕ) (a b r c : ℚ) (s : ℝ) : Prop where
  large_N : 66822 ≤ N
  input : c = 36/((N:ℚ)-6)
  cap : c ∈ Ioc (0:ℚ) (1/1856)
  index : 1 ≤ m
  branch : branches a b r c m
  elapsed : second.ell^m ≤ N ∧ (N:ℝ) ≤ 500000*second.ell^m
  rate : dim N ∈ domain
  cost : s < second.σ
  last : (15-variableZ (dim N))*s^2 -
    4*(variableZ (dim N)-3+2*c)*s+16*c = 0
  value : form a b (variableZ (dim N)) s m = 2*r

theorem from_drive {θ : ℝ} {n : ℕ} (h : 66822 ≤ N) (H : Drive second (dim N) (cOf N) θ n) :
    ∃ (m : ℕ) (a b r c : ℚ) (s : ℝ), Root N m a b r c s ∧
      (θ = 1 → m = n ∧ a = 587 ∧ b = 1276 ∧ r = 0) := by
  have hN : (66822:ℝ) ≤ N := by exact_mod_cast h
  let c : ℚ := 36/((N:ℚ)-6)
  have hc : cOf N = (c:ℝ) := by simp [c,cOf]
  obtain ⟨hp,_,_⟩ := large hN
  have hv : c ∈ Ioc (0:ℚ) (1/1856) := by
    rw [hc,rangeC,mem_Ioc] at hp
    rw [mem_Ioc]
    constructor
    · exact_mod_cast hp.1
    · apply (Rat.cast_le (K:=ℝ)).mp
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hp.2
  have hd := drive_cross H hp
  have ht := hd.quadratic
  rw [hc] at ht
  have hs : second.S (dim N) θ n < second.σ := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt H.index)
    rw [hk]
    exact (H.drop k).2.2.trans_le (H.drop k).2.1
  obtain ⟨hl,hu⟩ := partner_bounds hN H
  by_cases hθ : θ = 1
  · refine ⟨n,587,1276,0,c,_,⟨h,rfl,hv,H.index,Or.inl ⟨rfl,rfl,rfl⟩,
      ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_pos ell_pos _).le)⟩,
      hd.rate,hs,ht,?_⟩,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
    simpa using regular H hθ
  have hi : 2 ≤ n := ((certify hN H).2.resolve_left fun hh => hθ hh.1).1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt H.index)
  refine ⟨m,1,8,shift c m,c,_,⟨h,rfl,hv,by omega,Or.inr ⟨rfl,rfl,rfl⟩,
    ⟨(pow_le_pow_right₀ ell_gt.le (Nat.le_succ _)).trans hl,?_⟩,
    hd.rate,hs,ht,shifted H hc rfl hθ⟩,fun h => False.elim (hθ h)⟩
  rw [pow_succ] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left (show second.ell ≤ 5 by rw [ell_value];norm_num)
    (pow_pos ell_pos m).le]

theorem build_root (h : 66822 ≤ N) :
    ∃ (m : ℕ) (a b r c : ℚ) (s : ℝ), Root N m a b r c s := by
  obtain ⟨n,θ,H⟩ := selected (N:=(N:ℝ)) (by exact_mod_cast h)
  obtain ⟨m,a,b,r,c,s,hr,_⟩ := from_drive h H
  exact ⟨m,a,b,r,c,s,hr⟩

variable (H : Root N m a b r c s)
include H

theorem Root.poly : aeval (variableZ (dim N)) (equation a b r c m) = 0 := by
  let z := variableZ (dim N)
  let E := aeval z (G a b m)+(r:ℝ)
  let F := aeval z (J a b m)
  have he : 2*E = F*s := by
    have ht := H.value
    unfold form at ht
    dsimp only [E,F,z]
    linarith only [ht]
  have hv : (15-z)*E*E-2*(z+(-3+2*c))*E*F+4*c*F*F = 0 := by
    have hq := H.last
    change (15-z)*s^2 - 4*(z-3+2*c)*s+16*c = 0 at hq
    rw [show E = F*s/2 by linarith only [he]]
    linarith only [congrArg (fun x => x*F^2) hq]
  simpa [equation,E,F,z] using hv

end Sumsets.Spectra.IntegerFamily
