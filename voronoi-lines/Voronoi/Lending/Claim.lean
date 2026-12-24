import Voronoi.Lending.Group

/-!
# Giving a whole mark a single root
-/

namespace Voronoi.Lending

open Finset Exponent Exponent.Count Exponent.Spatial Anchors Breadth
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {d t g a : ι → ℝ} {V : ι → Finset E}
variable {x y : E} {i j : ι} {n D : ℕ} {h : ℝ}


namespace Layout
variable (b : Layout M V d t g a h)
include b

/-- Claim every contact at the group scale. A higher claim at
even one contact captures the entire mark by padding. -/
theorem assign (p : Claims f M V a 1) (s : ∀ i ∈ M, V i ⊆ A)
    (eq : ∀ i j, a i = a j → p.q i = p.q j) (u : i ∈ M) (fit : f.Padded (V i) (d i)) :
    ∃ j ∈ M, Uses V d h i j ∧ (i ≠ j → g i < g j) ∧ ∀ x ∈ V i, p.level x = p.q j := by
  obtain ⟨x,m,top⟩ := exists_max_image (V i) p.level (b.full u)
  have v := s _ u m
  have above (x) (l : x ∈ V i) : p.q i ≤ p.level x :=
    p.largest _ (s _ u l) i u ⟨x,l,rfl⟩
  rcases (above _ m).eq_or_lt with l|l
  · exact ⟨i,u,.inl rfl,fun e => (e rfl).elim,fun y n =>
      le_antisymm ((top _ n).trans_eq l.symm) (above _ n)⟩
  have r := p.here x v
  have rise := b.ordered p s eq u r l
  have gap := b.higher p u r rise
  obtain ⟨k,y,z⟩ := f.single fit gap
  have cover (w) (m₀ : w ∈ V i) : f.point (p.level x) x = f.point (p.level x) w :=
    f.coarser y.le (z _ m _ m₀)
  have small : f.scale (p.level x) ≤ h*d (p.owner x) := by
    have d := (p.small (p.owner x)).resolve_left (Nat.ne_of_gt ((Nat.zero_le _).trans_lt l))
    rw [one_mul] at d
    exact d.trans (b.low _ r)
  refine ⟨_,r,.inr ⟨gap.trans_le small,?_⟩,fun _ => rise,fun w n =>
    le_antisymm (top _ n) (p.inherit_level v (s _ u n) (cover _ n))⟩
  obtain ⟨q,mq,e⟩ := p.atCell _ v
  refine ⟨q,mq,?_⟩
  intro w n
  have c := f.near (p.level x) q (s _ r mq)
  rw [show f.point (p.level x) q = f.point (p.level x) x from e,cover _ n] at c
  linarith only [c,small,f.near (p.level x) w (s _ u n),
    dist_triangle_left w q (f.point (p.level x) w)]

end Layout

end
end Voronoi.Lending
