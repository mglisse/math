import Voronoi.RailSlice.Boundary

/-!
# Order from the two boundaries of the strip
-/

namespace Voronoi.RailSlice

open Finset Exponent Exponent.Mixed CenterSlice TiltedLevel SideRails StripPaths
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}

theorem draw (V : Finset ι) (x : ι → α) (y : ι → β)
    (w : Free A B f O L) (p : ∀ e, Lane A B (x e) (y e) f O L) :
    Drawing V x y (fun e => (p e).full) (chart f O) (-(2*L)) (2*L)
      (fun i => rail (A i) f O (2*L)) (fun j => rail (B j) (turn f) O (2*L)) :=
  ⟨chart_continuous f O,fun e _ => (p e).across,
    fun e _ z _ d => (p e).left.boundary (p z).left d (w.left _ _),
    fun e _ z _ d => mt turn_eq ((p e).right.boundary (p z).right d (w.right _ _)),
    fun e _ z _ d g _ v _ u => (p e).disjoint (p z) w d g v u⟩

open Nearest

theorem blocks {χ : Option ℕ} {S : Sample E χ} {q : ℕ} (G : TestGraph S q)
    (w : Free G.A G.B f O L)
    (p : ∀ e, Nonempty (Lane G.A G.B (G.l e) (G.m e) f O L)) : SixEdges.Blocks G :=
  (draw G.edges G.l G.m w (fun e => Classical.choice (p e))).blocks

end
end Voronoi.RailSlice
