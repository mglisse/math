import Voronoi.Exponent.TallPrecision
import Voronoi.Exponent.ParabolicArc

/-!
# Separate wins at one height and along a segment

The strict win predicates contain three horizontal boxes. The split
between close and separated chords can be made from one witness
after the first height is chosen.
-/

namespace Voronoi.Exponent.Tall

open Height Local Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type*} {A : α → Site E} {B : β → Site E}
variable {i : α} {j : β} {N X : E} {H K c ξ σ : ℝ} {u : Units E}
variable {n : ℕ} {a : ℕ → ℝ} {V : Finset ι} {l : ι → α} {m : ι → β}
variable {W Q R : Set E}

def Narrow (W : Set E) (ξ : ℝ) : Prop := ∀ x ∈ W, ∀ y ∈ W, ‖x-y‖ ≤ ξ

structure Contact (N X : E) (i : Site E) (Q : Set E) (K c : ℝ) : Prop where
  mem : axis N X i ∈ Q
  foot : ‖i.foot X‖ ≤ K
  depth : c ≤ ‖rad N X i‖

structure Mark (N X : E) (A : α → Site E) (B : β → Site E) (i : α) (j : β)
    (W Q R : Set E) (K c : ℝ) : Prop where
  center : h N X ∈ W
  bound : ‖h N X‖ ≤ K
  left : Contact N X (A i) Q K c
  right : Contact N X (B j) R K c
  win : Mixed.Win A B i j X

def Hit (N : E) (A : α → Site E) (B : β → Site E) (i : α) (j : β)
    (W Q R : Set E) (K c t : ℝ) : Prop :=
  ∃ X, z N X = t ∧ Mark N X A B i j W Q R K c

structure Segment (u : Units E) (X : E) (A : α → Site E) (B : β → Site E)
    (V : Finset ι) (l : ι → α) (m : ι → β) (W Q R : Set E) (K c : ℝ) : Prop where
  usedLeft : ∀ i, ∃ y ∈ V, l y = i
  usedRight : ∀ i, ∃ y ∈ V, m y = i
  hit : ∀ t ∈ Icc (z u.s.N X) (z u.s.N X+u.A), ∀ y ∈ V,
    Hit u.s.N A B (l y) (m y) W Q R K c t

theorem Segment.wins (s : Segment u X A B V l m W Q R K c)
    (low : Low u X H K ξ) (center : h u.s.N X ∈ W) (ws : Narrow W ξ)
    (small : ξ ≤ σ) (pos : ∀ k, 0 < a k) (hi : ∀ k, a k ≤ 1) :
    BipartiteWins u.s (u.query X) u.s.N 0 (u.site ∘ A) (u.site ∘ B) V l m n σ a := by
  have hit (t : ℝ) (pt : 0 ≤ t) (ht : t ≤ 1) (y : ι) (hy : y ∈ V) :
      ∃ Y, Arc (u.query X) u.s.N 0 Y t σ ∧ Both u.s (u.site ∘ A) (u.site ∘ B) (l y) (m y) Y := by
    have mem : z u.s.N X + t*u.A ∈ Icc (z u.s.N X) (z u.s.N X+u.A) :=
      ⟨le_add_of_nonneg_right (mul_nonneg pt u.pa.le),
        add_le_add_right (mul_le_of_le_one_left u.pa.le ht) _⟩
    obtain ⟨Y,ht,mk⟩ := s.hit _ mem y hy
    exact ⟨u.query Y,(low.arc ht (ws _ mk.center _ center)).trans small,mk.win.transfer u⟩
  refine ⟨s.usedLeft,s.usedRight,?_,fun k _ => hit _ (pos k).le (hi k)⟩
  intro y hy
  obtain ⟨Y,p,w⟩ := hit 0 le_rfl zero_le_one _ hy
  exact ⟨Y,by simpa [Arc] using p,w⟩

theorem Segment.base (s : Segment u X A B V l m W Q R K c)
    (low : Low u X H K ξ) (key : Mark u.s.N X A B i j W Q R K c)
    (ws : Narrow W ξ) (qs : Narrow Q ξ) (rs : Narrow R ξ)
    (left : ∀ k, Data u.s.N (A k) u.base H K)
    (right : ∀ k, Data u.s.N (B k) u.base H K) (proper : Proper A B X) :
    AtBase u X A B i j H K c ξ := by
  have atX : z u.s.N X ∈ Icc (z u.s.N X) (z u.s.N X+u.A) := ⟨le_rfl,le_add_of_nonneg_right u.pa.le⟩
  refine ⟨low,⟨left,key.left.foot,key.left.depth,?_⟩,
    ⟨right,key.right.foot,key.right.depth,?_⟩,key.win.tie,proper⟩
  · intro k
    obtain ⟨y,hy,rfl⟩ := s.usedLeft k
    obtain ⟨Y,ht,mk⟩ := s.hit _ atX _ hy
    exact foot_box u.s.unit ht (ws _ mk.center _ key.center) (qs _ mk.left.mem _ key.left.mem)
  · intro k
    obtain ⟨y,hy,rfl⟩ := s.usedRight k
    obtain ⟨Y,ht,mk⟩ := s.hit _ atX _ hy
    exact foot_box u.s.unit ht (ws _ mk.center _ key.center) (rs _ mk.right.mem _ key.right.mem)

end Voronoi.Exponent.Tall
