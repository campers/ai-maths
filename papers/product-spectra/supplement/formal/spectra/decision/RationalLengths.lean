module

public import RationalRescale

/-! Enumerate only lengths permitted by the geometric growth bound. The ceiling is termination fuel. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Many

namespace Book

def powers (g c : ℚ) : ℕ → List ℕ
  | 0 => if c ≤ 1 then [0] else []
  | k+1 => if c ≤ 1 then 0 :: (powers g (g*c) k).map Nat.succ else []

theorem power_mem {g c : ℚ} {k n : ℕ} (hg : 1 ≤ g) (hc : 0 < c)
    (hn : n ≤ k) (h : g^n*c ≤ 1) : n ∈ powers g c k := by
  induction k generalizing c n with
  | zero =>
    have he : n = 0 := by omega
    subst n
    simp only [pow_zero,one_mul] at h
    simp [powers,h]
  | succ k ih =>
    have he := (le_mul_of_one_le_left hc.le (one_le_pow₀ hg)).trans h
    rw [powers,ite_eq_left he]
    cases n with
    | zero => exact List.mem_cons_self
    | succ n =>
      rw [pow_succ,mul_assoc] at h
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨n,ih (mul_pos (zero_lt_one.trans_le hg) hc) (by omega) h,rfl⟩

def fuel (B : Book) (i : ℚ) : ℕ := ⌈(1/B.cut i-1)/(B.growth-1)⌉₊

def lengths (B : Book) (i : ℚ) : List ℕ :=
  powers B.growth (B.cut i) (B.fuel i)

def before (B : Book) (j : ℚ) : List ℕ :=
  0 :: (B.lengths j).map Nat.succ

def after (B : Book) : List ℕ :=
  ((B.I.filter fun i => decide (0 < B.a i)).flatMap B.lengths).eraseDups

def pairs (B : Book) (j : ℚ) : List (ℕ × ℕ) :=
  ((B.before j).product B.after).mergeSort fun p q =>
    decide (p.1+p.2 < q.1+q.2 ∨ (p.1+p.2 = q.1+q.2 ∧ p.2 ≤ q.2))

def visit (B : Book) (d j : ℚ) : Bool :=
  (B.pairs j).any fun p => Stage.tryPair B d j p.1 p.2

theorem visit_iff (B : Book) (d j : ℚ) :
    B.visit d j ↔ ∃ m ∈ B.before j, ∃ n ∈ B.after, Stage.tryPair B d j m n = true := by
  rw [visit,List.any_eq_true]
  constructor
  · rintro ⟨⟨m,n⟩,h,hh⟩
    obtain ⟨hm,hn⟩ := List.mem_product.mp (List.mem_mergeSort.mp h)
    exact ⟨m,hm,n,hn,hh⟩
  rintro ⟨m,hm,n,hn,hh⟩
  exact ⟨(m,n),List.mem_mergeSort.mpr (List.mem_product.mpr ⟨hm,hn⟩),hh⟩

def test (B : Book) (d : ℚ) : Bool :=
  B.endpoints d && B.I.all fun j => decide (¬ 0 < B.a j) || B.visit d j

end Book

namespace Matches

variable {B : Book} {D : Data} {i j d : ℚ} {m n : ℕ}
variable (h : Matches B D)
include h

theorem fuel (hi : i ∈ B.I) : B.fuel i = Finite.limit D i := by
  have go (r : ℚ) : ⌈r⌉₊ = ⌈(r : ℝ)⌉₊ := by
    have he (k : ℕ) : ⌈r⌉₊ ≤ k ↔ ⌈(r : ℝ)⌉₊ ≤ k := by
      rw [Nat.ceil_le,Nat.ceil_le]
      norm_cast
    exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
  rw [Book.fuel,go]
  simp [Finite.limit,h.cut hi,h.growth]

theorem length (hi : i ∈ B.I) (ha : 0 < D.a i) (he : D.growth^n*Many.cut D i ≤ 1) :
    n ∈ B.lengths i := by
  have hg : (1:ℝ) ≤ B.growth := h.growth.symm ▸ D.gt.le
  have hc : (0:ℝ) < B.cut i := by rw [h.cut hi]; exact cut_pos (h.mem _ hi) ha
  apply Book.power_mem (by exact_mod_cast hg) (by exact_mod_cast hc)
  · rw [h.fuel hi]
    exact Finite.bound_steps (h.mem _ hi) ha he
  rw [← h.growth,← h.cut hi] at he
  exact_mod_cast he

theorem before (hj : j ∈ B.I) (ha : 0 < D.a j) (he : D.growth^(m-1)*Many.cut D j ≤ 1) :
    m ∈ B.before j := by
  cases m with
  | zero => exact List.mem_cons_self
  | succ k =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,h.length hj ha he,rfl⟩)

theorem after (he : ∃ i ∈ D.I, 0 < D.a i ∧ D.growth^n*Many.cut D i ≤ 1) :
    n ∈ B.after := by
  obtain ⟨z,hz,ha,hh⟩ := he
  obtain ⟨i,hi,rfl⟩ := h.image z hz
  rw [Book.after,List.mem_eraseDups,List.mem_flatMap]
  exact ⟨i,List.mem_filter.mpr ⟨hi,decide_eq_true ((h.positive hi).mpr ha)⟩,h.length hi ha hh⟩

theorem visit (hj : j ∈ B.I) (ha : 0 < D.a j) (hd : 0 ≤ (d : ℝ)) (hw : Permit D d D.W) :
    B.visit d j ↔ Trip D d j := by
  have hj' := h.mem _ hj
  simp only [Book.visit_iff,Stage.tryPair_iff h hj ha hd hw,Stage.normalized_iff hj' ha]
  constructor
  · rintro ⟨m,_,n,_,r,p,P,Q,hr,hp,hc,hm,hb,hf,hv,hn,hq,hi,ht⟩
    exact ⟨r,p,P,Q,m,n,hr,hp,hc,hm,hb,hf,hv,hn,hq,hi,ht⟩
  rintro ⟨r,p,P,Q,m,n,hr,hp,hc,hm,hb,hf,hv,hn,hq,hi,ht⟩
  obtain ⟨hx,hy⟩ := counts D d j hj' ha m n _ P Q hm hb hn hi
  exact ⟨m,h.before hj ha hx,n,h.after hy,r,p,P,Q,hr,hp,hc,hm,hb,hf,hv,hn,hq,hi,ht⟩

theorem test (hd : 0 ≤ (d : ℝ)) : B.test d ↔ Test D d := by
  simp only [Book.test,Bool.and_eq_true,h.endpoints,List.all_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,← imp_iff_not_or,Test]
  rw [← h.rows]
  refine and_congr_right fun he => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [h.positive hj]
  exact forall_congr' fun ha => h.visit hj ha hd he.1

end Matches

end Sumsets.Spectra.Decide
