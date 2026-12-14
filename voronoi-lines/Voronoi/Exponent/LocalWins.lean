import Voronoi.Exponent.Active
import Voronoi.Exponent.LocalWitness

/-!
# Strict edge witnesses in the close test

The only assumption about one-variable decomposition is externalized
as a finite set of cuts. The test only uses the labels of its graph.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α ι : Type*} {S : α → Site E} {V : Finset α} {G : α → α → Prop}
variable {s : Scale E} {f : Frame E} {O T : E} {i j : α}
variable {K a b d ξ η ε θ x y t : ℝ} {I : Set ℝ}

/-- The two sites indexed by i and j are the exact maximizers. -/
structure PairWin (s : Scale E) (S : α → Site E) (V : Finset α) (i j : α)
    (Y : E) : Prop where
  equal : s.f (S j) Y = s.f (S i) Y
  strict : ∀ k ∈ V, k ≠ i → k ≠ j → s.f (S k) Y < s.f (S i) Y

theorem PairWin.left {Y : E} (h : PairWin s S V i j Y)
    {k : α} (hk : k ∈ V) : s.f (S k) Y ≤ s.f (S i) Y := by
  by_cases a : k = i
  · exact a ▸ le_rfl
  by_cases b : k = j
  · exact b.symm ▸ h.equal.le
  exact (h.strict k hk a b).le

def Hit (s : Scale E) (f : Frame E) (O T : E) (S : α → Site E) (V : Finset α)
    (i j : α) (ξ t y : ℝ) : Prop :=
  |y| ≤ ξ*t ∧ ∃ x : ℝ, |x| ≤ ξ*t ∧ PairWin s S V i j (O + disp f T t y x)

/-- A finite cut set for the edge predicates and their height
selections on a list of candidate intervals. -/
def Cuts (s : Scale E) (f : Frame E) (O T : E) (S : α → Site E) (V : Finset α)
    (G : α → α → Prop) (ξ : ℝ) (W : Finset ι) (R : ι → Set ℝ) (C : Finset ℝ) : Prop :=
  ∀ w ∈ W, (∀ t ∈ R w, t ∉ C) → ∀ i ∈ V, ∀ j ∈ V, G i j →
    (∃ t ∈ R w, ∃ y, Hit s f O T S V i j ξ t y) →
    ∃ g : ℝ → ℝ, ContinuousOn g (R w) ∧ ∀ t ∈ R w, Hit s f O T S V i j ξ t (g t)

theorem Hit.location (h : Hit s f O T S V i j ξ t y)
    (pt : 0 < t) (small : ξ ≤ K) :
    ∃ Z : E, Tube f.N T K ξ Z ∧ PairWin s S V i j (O+t • Z) := by
  obtain ⟨hy,x,hx,win⟩ := h
  obtain ⟨Z,tube,eq⟩ := to_tube f T pt
    (hy.trans (mul_le_mul_of_nonneg_right small pt.le)) hx
  rw [eq] at win
  exact ⟨Z,tube,win⟩

theorem Hit.box (h : Hit s f O T S V i j ξ t y)
    (dir : Transverse f T a b) (pθ : 0 < θ) (width : 0 < η) (tiny : ξ ≤ η/8)
    (ht : t ∈ Icc (θ-θ/2) (θ+θ/2)) :
    y ∈ Ioo (-(η*θ/4)) (η*θ/4) ∧ ∃ x ∈ Icc (-(η*θ/4)) (η*θ/4),
      (affine s O dir).F (S j) t y x = (affine s O dir).F (S i) t y x ∧
      ∀ k ∈ V, k ≠ i → k ≠ j →
        (affine s O dir).F (S k) t y x < (affine s O dir).F (S i) t y x := by
  have pos : 0 < t := by linarith only [ht.1,pθ]
  have z : ξ*t < η*θ/4 := by
    linarith only [mul_le_mul tiny ht.2 pos.le (by positivity),mul_pos width pθ]
  obtain ⟨hy,x,hx,win⟩ := h
  refine ⟨abs_lt.mp (hy.trans_lt z),x,abs_le.mp (hx.trans z.le),?_,?_⟩
  · have eq := win.equal
    unfold Scale.f at eq
    exact (div_left_inj' (pow_ne_zero 2 s.pos.ne')).mp eq
  · intro k hk a b
    exact (unscale _ _ _ _).mpr (win.strict _ hk a b)

structure Trial (s : Scale E) (f : Frame E) (O T : E) (S : α → Site E)
    (V : Finset α) (G : α → α → Prop) (ξ d : ℝ) (I : Set ℝ) : Prop where
  span : ∀ t ∈ I, 0 < t ∧ t ≤ 1 ∧ d ≤ ξ*t
  hit : ∀ i ∈ V, ∀ j ∈ V, G i j → ∃ t ∈ I, ∃ y, Hit s f O T S V i j ξ t y

theorem Trial.winner (run : Trial s f O T S V G ξ d I)
    (active : Layers.Active G V) (small : ξ ≤ K) (hi : i ∈ V) (hj : j ∈ V) :
    ∃ t ∈ I, ∃ Z : E, Tube f.N T K ξ Z ∧ s.f (S j) (O+t • Z) ≤ s.f (S i) (O+t • Z) := by
  obtain ⟨k,hk,ik⟩ := active _ hi
  obtain ⟨t,ht,y,h⟩ := run.hit _ hi _ hk ik
  obtain ⟨Z,tube,win⟩ := h.location (run.span _ ht).1 small
  exact ⟨t,ht,Z,tube,win.left hj⟩

theorem Trial.outer (run : Trial s f O T S V G ξ d I)
    (active : Layers.Active G V) (small : ξ ≤ K) (hi : i ∈ V) (hj : j ∈ V) :
    Outer s O f.N T (S i) (S j) K ξ d I :=
  ⟨run.span,run.winner active small hi hj,run.winner active small hj hi⟩

end Voronoi.Exponent.Local
