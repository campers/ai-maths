module

public import SieveSmall

/-! Large denominators. At fixed p use the rational centre p*(m/p+a/b).
For denominators divisible by p work across all primes with the unscaled centre. -/

public section
noncomputable section
open Set Filter
namespace Sumsets.Sieve

variable {p b : ℕ} {l c Z B S T F P κ : ℝ} {N : ℕ}

@[expose] def Clean (Z P κ S F : ℝ) (p : ℕ) : Prop :=
  ∀ (m a : ℤ) (b : ℕ), S ≤ (b:ℝ) → (b : ℝ) ≤ P^κ → p ∣ b →
    |Z-((m:ℝ)/p+(a:ℝ)/b)| ≤ 2/(b:ℝ)^F → False

@[expose] def Bands (S T F P κ : ℝ) (N : ℕ) : Prop :=
  1 ≤ S ∧ 1 < T ∧ 2 < F ∧ T^4 ≤ S^(F-2) ∧ P^κ < T^N

theorem Bands.block (h : Bands S T F P κ N) (hs : S ≤ B) : B^2 * T^4 ≤ B^F := by
  have hp := zero_lt_one.trans_le (h.1.trans hs)
  have ht := h.2.2.2.1.trans (Real.rpow_le_rpow (by linarith [h.1]) hs
    (sub_nonneg.mpr h.2.2.1.le))
  rw [Real.rpow_sub hp,Real.rpow_two,le_div_iff₀ (by positivity)] at ht
  rwa [mul_comm]

theorem Bands.locate (h : Bands S T F P κ N) (hs : S ≤ b) (hu : (b : ℝ) ≤ P^κ) :
    ∃ i ∈ (↑(Finset.range N) : Set ℕ), T^i*S ≤ b ∧ (b:ℝ) ≤ T*(T^i*S) := by
  have hp := zero_lt_one.trans_le h.1
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_div hp).mpr hs) h.2.1
  rw [le_div_iff₀ hp] at hi
  rw [div_lt_iff₀ hp,pow_succ',mul_assoc] at hi'
  refine ⟨i,Finset.mem_range.mpr ?_,hi,hi'.le⟩
  by_contra! hh
  have := ((pow_le_pow_right₀ h.2.1.le hh).trans
    (le_mul_of_one_le_right (by have := h.2.1; positivity) h.1)).trans (hi.trans hu)
  exact h.2.2.2.2.not_ge this

theorem Bands.lower (h : Bands S T F P κ N) (j : ℕ) : S ≤ T^j*S :=
  le_mul_of_one_le_left (zero_le_one.trans h.1) (one_le_pow₀ h.2.1.le)

theorem Bands.price (h : Bands S T F P κ N) (hs : S ≤ B) {Q : ℝ} (hq : 0 < Q) :
    1+4*(T*B)^2/(B^F/Q) ≤ 1+4*Q/T^2 := by
  have hb := zero_lt_one.trans_le (h.1.trans hs)
  have ht := zero_lt_one.trans h.2.1
  rw [add_le_add_iff_left]
  field_simp
  linarith only [h.block hs]

theorem scaled {m a : ℤ} (hp : 0 < (p:ℝ)) (hB : 0 < B) (hf : 0 ≤ F)
    (hb : B ≤ b) (hu : (b:ℝ) ≤ T*B)
    (he : |Z-((m:ℝ)/p+(a:ℝ)/b)| ≤ 2/(b:ℝ)^F) :
    ((m:ℝ)+p*(a:ℝ)/b) ∈ Cover.Centres (p*Z) (B^F/p) (T*B) := by
  have hb' := hB.trans_le hb
  refine ⟨?_,m*b+p*a,b,by exact_mod_cast hb',hu,?_⟩
  · have hh : (m:ℝ)+p*(a:ℝ)/b-p*Z = p*((m:ℝ)/p+(a:ℝ)/b-Z) := by field_simp
    rw [hh,abs_mul,abs_of_pos hp,abs_sub_comm,div_div_eq_mul_div,
      show (2:ℝ)*p/B^F = p*(2/B^F) by ring]
    exact mul_le_mul_of_nonneg_left (he.trans (div_le_div_of_nonneg_left
      (by norm_num) (by positivity) (Real.rpow_le_rpow hB.le hb hf))) hp.le
  · push_cast
    field_simp

theorem hit_large (h : Bands S T F P κ N) (hl : 2*l < 1) (hp : p.Prime)
    (hc : Clean Z P κ S F p) :
    Count (Hit p c l Z F S (P^κ)) ((N:ℝ)*(1+4*p/T^2)) := by
  have h₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  let G := fun i : ℕ => ⋃ w ∈ Cover.Centres (p*Z) ((T^i*S)^F/p) (T*(T^i*S)), Fibre p c l w
  have hg (i : ℕ) : Count (G i) (1+4*p/T^2) := by
    have hb := zero_lt_one.trans_le (h.1.trans (h.lower i))
    have hm := (Count.centres (p*Z) (L := T*(T^i*S)) (by positivity : 0 < (T^i*S)^F/p))
      |>.up (h.price (h.lower i) h₀)
    simpa only [mul_one] using hm.bundle zero_le_one (G := Fibre p c l)
      (fun _ _ => fibre_count hl hp)
  have hn : Count (↑(Finset.range N) : Set ℕ) N := ⟨_,Subset.rfl,by simp⟩
  have ht := h.2.1
  refine (hn.bundle (by positivity : 0 ≤ 1+4*p/T^2) (G := G) (fun i _ => hg i)).restrict ?_
  rintro m ⟨hm,b,a,hb,hu,he⟩
  obtain ⟨i,hi,h₁,h₂⟩ := h.locate hb hu
  have hh := zero_lt_one.trans_le (h.1.trans (h.lower i))
  exact mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨_,scaled h₀ hh (by linarith [h.2.2.1])
    h₁ h₂ he,hm,b,a,by exact_mod_cast hh.trans_le h₁,fun hd => hc m a b hb hu hd he,rfl⟩⟩

@[expose] def Divisors (P κ w : ℝ) : Set ℕ :=
  {p | ∃ q : ℚ, (q:ℝ) = w ∧ (q.den:ℝ) ≤ P^κ ∧ p.Prime ∧ P < p ∧ p ∣ q.den}

theorem divisors_count (hp : 1 < P) (hk : 0 ≤ κ) (w : ℝ) :
    Count (Divisors P κ w) κ := by
  rcases (Divisors P κ w).eq_empty_or_nonempty with he|⟨p,q,rfl,hq,_⟩
  · rw [he]
    exact Count.empty hk
  apply (prime_divisors hp q.den_pos hq).restrict
  rintro j ⟨u,hu,_,hh⟩
  cases Rat.cast_injective hu
  exact hh

@[expose] def BadPrimes (Z P κ S F : ℝ) : Set ℕ :=
  {p | ∃ (b : ℕ) (q : ℚ), S ≤ b ∧ (b:ℝ) ≤ P^κ ∧ (q.den:ℝ) ≤ b ∧
     |Z-(q:ℝ)| ≤ 2/(b:ℝ)^F ∧ p ∈ Divisors P κ q}

theorem bad_count (h : Bands S T F P κ N) (hp : 1 < P) (hk : 0 ≤ κ) :
    Count (BadPrimes Z P κ S F) ((N:ℝ)*(5*κ)) := by
  let G := fun i : ℕ => ⋃ w ∈ Cover.Centres Z ((T^i*S)^F) (T*(T^i*S)), Divisors P κ w
  have hg (i : ℕ) : Count (G i) (5*κ) := by
    have hb := zero_lt_one.trans_le (h.1.trans (h.lower i))
    have hh := h.price (h.lower i) zero_lt_one
    rw [div_one,mul_one] at hh
    have h₁ : 1+4/T^2 ≤ (5:ℝ) := by
      have ht := one_le_pow₀ h.2.1.le (n := 2)
      linarith [div_le_self (by norm_num : (0:ℝ) ≤ 4) ht]
    have hm := (Count.centres Z (L := T*(T^i*S)) (by positivity : 0 < (T^i*S)^F))
      |>.up (hh.trans h₁)
    exact hm.bundle hk (G := Divisors P κ) (fun w _ => divisors_count hp hk w)
  have hn : Count (↑(Finset.range N) : Set ℕ) N := ⟨_,Subset.rfl,by simp⟩
  refine (hn.bundle (by positivity : 0 ≤ 5*κ) (G := G) (fun i _ => hg i)).restrict ?_
  rintro p ⟨b,q,hb,hu,hq,he,hp'⟩
  obtain ⟨i,hi,h₁,h₂⟩ := h.locate hb hu
  have hh := zero_lt_one.trans_le (h.1.trans (h.lower i))
  refine mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨(q:ℝ),⟨?_,q.num,q.den,q.den_pos,
    hq.trans h₂,Rat.cast_def q⟩,hp'⟩⟩
  rw [abs_sub_comm]
  exact he.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (Real.rpow_le_rpow hh.le h₁ (by linarith [h.2.2.1])))

theorem reduced (m a : ℤ) (hp : 0 < (p:ℝ)) (hb : 0 < (b:ℝ)) (hd : p ∣ b) :
    ∃ q : ℚ, (q:ℝ) = (m:ℝ)/p+(a:ℝ)/b ∧ q.den ∣ b := by
  obtain ⟨j,hj⟩ := hd
  refine ⟨Rat.divInt (m*j+a) b,?_,Int.ofNat_dvd.mp (Rat.den_dvd _ _)⟩
  rw [Rat.cast_divInt]
  push_cast
  have he : (b:ℝ) = p*(j:ℝ) := by exact_mod_cast hj
  field_simp
  linear_combination -m*he

@[expose] def Miss (Z P κ t : ℝ) : Prop :=
  1 < κ → ¬∃ q : ℚ, (q.den:ℝ) ≤ P^(κ-1) ∧ |Z-(q:ℝ)| ≤ 1/(P*q.den)^t

theorem clean_one (hP : 1 < P) (hk : κ ≤ 1) (hp : P < p) (hs : 1 ≤ S) :
    Clean Z P κ S F p := by
  intro _ _ b hb hu hd _
  have hg : 0 < b := by exact_mod_cast zero_lt_one.trans_le (hs.trans hb)
  have h₁ : (p:ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd hg hd
  have h₂ := hu.trans (Real.rpow_le_rpow_of_exponent_le hP.le hk)
  rw [Real.rpow_one] at h₂
  exact hp.not_ge (h₁.trans h₂)

theorem clean_of_miss {t : ℝ} (hP : 1 < P) (hs : 1 ≤ S) (ht : 0 < t) (hg : t < F)
    (hu : 2 ≤ P^(F-t)) (h : Miss Z P κ t)
    (hp : p.Prime) (h₁ : P < p) (hn : p ∉ BadPrimes Z P κ S F) : Clean Z P κ S F p := by
  rcases le_or_gt κ 1 with hk|hk
  · exact clean_one hP hk h₁ hs
  intro m a b hb h₂ hd he
  have hp' := (zero_lt_one.trans hP).trans h₁
  have hb' := zero_lt_one.trans_le (hs.trans hb)
  have hb₀ : 0 < b := by exact_mod_cast hb'
  obtain ⟨q,hq,hq'⟩ := reduced m a hp' hb' hd
  rw [← hq] at he
  have h₃ : (q.den:ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd hb₀ hq'
  have hnd : ¬p ∣ q.den :=
    fun hf => hn ⟨b,q,hb,h₂,h₃,he,q,rfl,h₃.trans h₂,hp,h₁,hf⟩
  have h₄ := (hp.coprime_iff_not_dvd.mpr hnd).mul_dvd_of_dvd_of_dvd hd hq'
  have h₅ : (p:ℝ)*q.den ≤ b := by exact_mod_cast Nat.le_of_dvd hb₀ h₄
  have h₆ := (mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg (α := ℝ) q.den)).trans h₅
  have hP' := zero_lt_one.trans hP
  have hq₀ : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
  refine h hk ⟨q,?_,he.trans ?_⟩
  · rw [Real.rpow_sub hP',Real.rpow_one,le_div_iff₀ hP',mul_comm]
    exact h₆.trans h₂
  · have h₇ := (le_mul_of_one_le_right hP'.le hq₀).trans h₆
    have ha := hu.trans (Real.rpow_le_rpow hP'.le h₇ (sub_nonneg.mpr hg.le))
    rw [Real.rpow_sub hb',le_div_iff₀ (by positivity)] at ha
    rw [div_le_div_iff₀ (by positivity) (by have := q.den_pos; positivity),one_mul]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₆ ht.le)
      (by norm_num : (0:ℝ) ≤ 2)).trans ha

end Sumsets.Sieve
