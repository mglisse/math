import Voronoi.RailSlice.Join

/-!
# Disjointness for two pairs with both endpoints different
-/

namespace Voronoi.RailSlice

open Finset Exponent Exponent.Mixed CenterSlice TiltedLevel SideRails StripPaths
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}

theorem reverse (h : Support A B i j f O L P X) :
    Support B A j i (turn f) O L P X :=
  ⟨h.flip.win,h.high,h.inside,h.flip.atLevel,h.flip.strict⟩

namespace Lane

variable (p : Lane A B i j f O L) (q : Lane A B k l f O L)

theorem clear (x : Support A B k l f O L P X) (m : Q ∈ p.full)
    (d : i ≠ k) (g : j ≠ l) : chart f O Q ≠ chart f O P := by
  rcases m with ⟨Y,y⟩|u|w
  · exact y.projected_ne x p.left.pos d g
  · exact p.left.clear_of x u d g
  exact mt turn_eq (p.right.clear_of (reverse x) w g d)

theorem disjoint (w : Free A B f O L) (d : i ≠ k) (g : j ≠ l)
    (m : P ∈ p.full) (n : Q ∈ q.full) : chart f O P ≠ chart f O Q := by
  rcases m with ⟨X,x⟩|u|u
  · exact (q.clear x n d.symm g.symm).symm
  · rcases n with ⟨Y,y⟩|v|v
    · exact p.left.clear_of y u d g
    · exact p.left.separate q.left d (w.left i k) u v
    exact p.left.opposite q.right u v
  rcases n with ⟨Y,y⟩|v|v
  · exact mt turn_eq (p.right.clear_of (reverse y) u g d)
  · exact (q.left.opposite p.right v u).symm
  exact mt turn_eq (p.right.separate q.right g (w.right j l) u v)

end Lane

end
end Voronoi.RailSlice
