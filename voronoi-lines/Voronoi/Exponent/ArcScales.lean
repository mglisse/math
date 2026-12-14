import Voronoi.Exponent.Arc

/-!
# A uniform finite list for the short arc reduction

The radii and the absolute distance tolerance can be chosen before
the actual direction, curve and labels. The number n below counts
candidate intervals, independently of the size of the line input.
-/

namespace Voronoi.Exponent.Local

open Set

variable {n i j : ℕ} {ξ δ c K r σ v : ℝ} {a : ℕ → ℝ}

structure Samples (n : ℕ) (ξ δ c K r σ : ℝ) (a : ℕ → ℝ) : Prop where
  pc : 0 < c
  px : 0 < ξ
  tiny : ξ ≤ 1
  pd : 0 < δ
  err : 0 < σ
  pos : ∀ i, 0 < a i
  unit : ∀ i, a i ≤ 1
  curve : ∀ i, a i*K ≤ δ*c/2
  radius : ∀ i, 2*(a i*K) ≤ r
  close : ∀ i < n, σ ≤ δ*(a i*c)/2
  inner : ∀ i < n, σ ≤ ξ*(a i*c)/2
  ratio : ∀ i j, i < j → 8*a j ≤ ξ^2*a i

theorem samples (n : ℕ) (px : 0 < ξ) (tiny : ξ ≤ 1) (pd : 0 < δ)
    (pc : 0 < c) (pk : 0 < K) (pr : 0 < r) :
    ∃ (a : ℕ → ℝ) (σ : ℝ), Samples n ξ δ c K r σ a := by
  let t := min 1 (min (δ*c/2/K) (r/2/K))
  let q := ξ^2/8
  let a := fun i : ℕ => t*q^i
  have pt : 0 < t := by unfold t; positivity
  have pq : 0 < q := by unfold q; positivity
  have upper : q ≤ 1 := by unfold q; nlinarith only [tiny,px]
  have pos (i : ℕ) : 0 < a i := mul_pos pt (pow_pos pq i)
  have ant : Antitone a := fun _ _ h =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pq.le upper h) pt.le
  have le (i : ℕ) : a i ≤ t := mul_le_of_le_one_right pt.le (pow_le_one₀ pq.le upper)
  let σ := min (δ*(a n*c)/2) (ξ*(a n*c)/2)
  have ps : 0 < σ := by have := pos n; unfold σ; positivity
  have b (i : ℕ) : a i ≤ min (δ*c/2/K) (r/2/K) := (le i).trans (min_le_right _ _)
  have u {i : ℕ} (hi : i < n) : a n*c ≤ a i*c :=
    mul_le_mul_of_nonneg_right (ant hi.le) pc.le
  refine ⟨a,σ,pc,px,tiny,pd,ps,pos,fun i => (le i).trans (min_le_left _ _),
    fun i => (le_div_iff₀ pk).mp ((b i).trans (min_le_left _ _)),?_,?_,?_,?_⟩
  · intro i
    linarith only [(le_div_iff₀ pk).mp ((b i).trans (min_le_right _ _))]
  · intro i hi
    exact (min_le_left _ _).trans (by linarith only [mul_le_mul_of_nonneg_left (u hi) pd.le])
  · intro i hi
    exact (min_le_right _ _).trans (by linarith only [mul_le_mul_of_nonneg_left (u hi) px.le])
  · intro i j ij
    have e : a (i+1) = a i*(ξ^2/8) := by simp only [a,pow_succ,q,mul_assoc]
    linarith only [e,ant (show i+1 ≤ j from ij)]

noncomputable def span (a : ℕ → ℝ) (v : ℝ) (i : ℕ) := Icc (a i*v/2) (2*(a i*v))

namespace Samples

variable (s : Samples n ξ δ c K r σ a)
include s

theorem gap (pv : 0 < v) (ij : i < j) {x y : ℝ}
    (hx : x ∈ span a v j) (hy : y ∈ span a v i) : x < y ∧ x ≤ ξ^2*y := by
  have py : 0 < y := (half_pos (mul_pos (s.pos i) pv)).trans_le hy.1
  have e : 2*x ≤ ξ^2*y := by
    linarith only [hx.2,mul_le_mul_of_nonneg_left hy.1 (sq_nonneg ξ),
      mul_le_mul_of_nonneg_right (s.ratio i j ij) pv.le]
  have q : ξ^2 ≤ 1 := by nlinarith only [s.px,s.tiny]
  have px : 0 < x := (half_pos (mul_pos (s.pos j) pv)).trans_le hx.1
  exact ⟨by linarith only [e,px,mul_le_of_le_one_left py.le q],
    by linarith only [e,px]⟩

theorem candidates (pv : 0 < v) : Candidates (Finset.range n) (span a v) ξ := by
  refine ⟨s.px,?_,?_⟩
  · intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases ne.lt_or_gt with ij|ji
    · exact lt_irrefl _ (s.gap pv ij hy hx).1
    · exact lt_irrefl _ (s.gap pv ji hx hy).1
  · intro i _ j _ ne
    rcases ne.lt_or_gt with ij|ji
    · exact Or.inr fun _ x _ y => (s.gap pv ij x y).2
    · exact Or.inl fun _ x _ y => (s.gap pv ji x y).2

theorem bounds (lo : c ≤ v) (hi : v ≤ K) (idx : i ∈ Finset.range n)
    {t : ℝ} (ht : t ∈ span a v i) : 0 < t ∧ t ≤ r ∧ σ ≤ ξ*t := by
  have pl := mul_pos (s.pos i) (s.pc.trans_le lo)
  have low := mul_le_mul_of_nonneg_left lo (s.pos i).le
  have high := mul_le_mul_of_nonneg_left hi (s.pos i).le
  exact ⟨(half_pos pl).trans_le ht.1,by linarith only [ht.2,high,s.radius i],
    by linarith only [s.inner i (Finset.mem_range.mp idx),
      mul_le_mul_of_nonneg_left low s.px.le,mul_le_mul_of_nonneg_left ht.1 s.px.le]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {O U T W X : E}

theorem along (lo : c ≤ v) (dir : U = v • T) (size : ‖W‖ ≤ K)
    (idx : i ∈ Finset.range n) (w : Arc O U W X (a i) σ) : Along O T X (a i*v) δ := by
  refine w.along dir (s.pos i) ?_ ?_
  · linarith only [s.curve i,mul_le_mul_of_nonneg_left size (s.pos i).le,
      mul_le_mul_of_nonneg_left lo s.pd.le]
  · linarith only [s.close i (Finset.mem_range.mp idx),
      mul_le_mul_of_nonneg_left lo (mul_pos s.pd (s.pos i)).le]

end Samples

end Voronoi.Exponent.Local
