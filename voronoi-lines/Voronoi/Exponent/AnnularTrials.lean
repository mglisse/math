import Voronoi.Exponent.TallTest

/-!
# Intervals of possible radii

Witnesses on a single annulus can be arbitrarily far apart in
radius ratio. Doubling each end outwards leaves disjoint intervals
that contain both the witnesses and the needed central test.
-/

namespace Voronoi.Exponent

open Set Finset Count Local Nearest

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}

namespace Count.Annuli

variable (A : Annuli n κ)

def interval (i : Fin n) := Icc (A.lo i/2) (2*A.hi i)

structure Fits (ξ r : ℝ) : Prop where
  pos : 0 < ξ
  tiny : ξ ≤ 1
  width : 8 ≤ ξ^2*κ
  cap : ∀ i, 2*A.hi i ≤ r

variable {A} (f : A.Fits ξ r)
include f

theorem Fits.large : 8 ≤ κ := by
  have p := f.pos
  have k : 0 < κ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) f.width) (sq_nonneg _)
  exact f.width.trans (mul_le_of_le_one_left k.le (pow_le_one₀ p.le f.tiny))

theorem Fits.step {i j : Fin n} (lt : i < j) : 8*A.hi i ≤ ξ^2*A.lo j :=
  calc
    _ ≤ ξ^2*κ*A.hi i := mul_le_mul_of_nonneg_right f.width ((A.lo_pos i).le.trans (A.valid i))
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (A.gaps lt) (sq_nonneg _)

theorem Fits.before {i j : Fin n} (lt : i < j) : Before ξ (A.interval i) (A.interval j) := by
  intro t ht u hu
  linarith only [ht.2,f.step lt,mul_le_mul_of_nonneg_left hu.1 (sq_nonneg ξ),
    (A.lo_pos i).trans_le (A.valid i)]

theorem Fits.candidates : Candidates univ A.interval ξ := by
  have apart (i j) (lt : i < j) : Disjoint (A.interval i) (A.interval j) := by
    refine Set.disjoint_left.mpr ?_
    intro x h g
    linarith only [h.2,g.1,A.gaps lt,mul_le_mul_of_nonneg_right f.large
      ((A.lo_pos i).le.trans (A.valid i)),(A.lo_pos i).trans_le (A.valid i)]
  refine ⟨f.pos,?_,?_⟩
  · intro i _ j _ ne
    exact ne.lt_or_gt.elim (apart i j) (fun lt => (apart j i lt).symm)
  · intro i _ j _ ne
    exact ne.lt_or_gt.imp f.before f.before

theorem Fits.inside (i : Fin n) {t : ℝ} (h : t ∈ A.interval i) :
    0 < t ∧ t ≤ r ∧ A.core ≤ ξ*t := by
  have p := f.pos
  have v := mul_le_mul_of_nonneg_right f.width A.core_pos.le
  have a := mul_le_mul_of_nonneg_left (A.near i) (sq_nonneg ξ)
  have w := mul_le_mul_of_nonneg_right (pow_le_of_le_one f.pos.le f.tiny (by
    decide : (2:ℕ) ≠ 0)) (A.lo_pos i).le
  exact ⟨(half_pos (A.lo_pos i)).trans_le h.1,h.2.trans (f.cap i),
    by linarith only [v,a,w,mul_le_mul_of_nonneg_left h.1 p.le,A.core_pos]⟩

omit f in
theorem center (i : Fin n) :
    Icc (A.lo i-A.lo i/2) (A.lo i+A.lo i/2) ⊆ A.interval i :=
  Icc_subset_Icc (by linarith) (by linarith only [A.valid i,A.lo_pos i])

omit f in
theorem expand (i : Fin n) {t : ℝ} (h : t ∈ Icc (A.lo i) (A.hi i)) :
    Icc (t/2) (2*t) ⊆ A.interval i :=
  Icc_subset_Icc (by linarith only [h.1]) (by linarith only [h.2])

end Count.Annuli

namespace Local

/-- All edge witnesses at the inner node and in the outer annuli. -/
structure Annular (s : Scale E) (G : TestGraph S q) (O T : E) (δ : ℝ)
    (A : Annuli n κ) : Prop where
  start : ∀ e, ∃ X, ‖X-O‖ ≤ A.core ∧ Both s G.A G.B (G.l e) (G.m e) X
  outer : ∀ k, ∀ e, ∃ t ∈ Icc (A.lo k) (A.hi k), ∃ X,
    Along O T X t δ ∧ Both s G.A G.B (G.l e) (G.m e) X

/-- Bounded cuts for continuous selections in the close test
and truth on intervals for the separated test. -/
structure AnnularCuts (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q D : ℕ) :
    Prop where
  close : ∀ {S : Sample E} (G : TestGraph S q) (s : Scale E) (f : Frame E) (O T : E)
    (ξ : ℝ) {n : ℕ} {κ : ℝ} (A : Annuli n κ),
      ∃ C : Finset ℝ, C.card ≤ D ∧ Cuts s f O T (Sum.elim G.A G.B) univ
        (Link G.edges G.l G.m) ξ univ A.interval C
  sep : ∀ {S : Sample E} (G : TestGraph S q) (s : Scale E) (g : Frame E) (O : E)
    (η : ℝ), FewCuts G.edges (fun e t =>
      ∃ X, Slice g O t η X ∧ Both s G.A G.B (G.l e) (G.m e) X) D

end Local
end Voronoi.Exponent
