import Voronoi.SideRails.Scale
import Voronoi.StripPaths.Drawing

/-!
# Extending a lifted path to both ends of a strip
-/

namespace Voronoi.RailSlice

open Finset Exponent Exponent.Mixed CenterSlice TiltedLevel SideRails StripPaths
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}

def slice (A : α → Site E) (B : β → Site E) (i : α) (j : β)
    (f : Frame E) (O : E) (L : ℝ) :=
  {P | ∃ X, Support A B i j f O L P X}

structure Lane (A : α → Site E) (B : β → Site E) (i : α) (j : β)
    (f : Frame E) (O : E) (L : ℝ) where
  left : End A B i j f O L
  right : End B A j i (turn f) O L
  path : JoinedIn (slice A B i j f O L) left.tip right.tip

namespace Lane

variable (p : Lane A B i j f O L) (q : Lane A B k l f O L)

def full : Set E :=
  {P | P ∈ slice A B i j f O L ∨ P ∈ p.left.segment ∨ P ∈ p.right.segment}

theorem joined : JoinedIn p.full (rail (B j) (turn f) O (2*L)) (rail (A i) f O (2*L)) :=
  ((p.right.joined.symm.mono (V:=p.full) fun _ m => .inr (.inr m)).trans
    (p.path.symm.mono fun _ m => .inl m)).trans (p.left.joined.mono fun _ m => .inr (.inl m))

theorem inside (h : P ∈ p.full) : -(2*L) ≤ along f O P ∧ along f O P ≤ 2*L := by
  rcases h with ⟨X,x⟩|l|r
  · exact abs_le.mp (size p.left.pos x.inside).le
  · have m := p.left.limits_of l
    exact ⟨by linarith only [m.1,p.left.limits.1,p.left.pos],m.2⟩
  have m := p.right.limits_of r
  rw [turn_along] at m
  constructor <;> linarith only [m.1,m.2,p.right.limits.1,p.right.pos]

theorem across : Across p.full (chart f O) (-(2*L)) (2*L)
    (rail (A i) f O (2*L)) (rail (B j) (turn f) O (2*L)) := by
  refine ⟨p.joined,?_,station p.left.dir _,fun _ m => p.inside m⟩
  have h := station (O:=O) p.right.dir (2*L)
  rw [turn_along] at h
  exact neg_eq_iff_eq_neg.mp h

end Lane

end
end Voronoi.RailSlice
