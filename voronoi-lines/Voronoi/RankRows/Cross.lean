import Voronoi.RankRows.Order

/-!
# Separated scales for every pair of incident columns
-/

namespace Voronoi.RankRows

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {U Z β : Type} [MetricSpace U] {S : Finset U} {f : Levels S}
variable {E W : Finset Z} {x y u v z : Z} {a : Bool} {V : Bool → Z → β}
variable {n m b h D j₀ k₀ : ℕ} {i j : Fin n} {l t : Fin (b+1)}
variable {K H G : ℝ} {w : Node f → ℕ} {O : Z → U} {X : Fin n → Z → Node f}

namespace Columns
variable (c : Columns X V E w O H)
include c
variable (p : Setup U D H K)
include p
variable (cap : Strips.steps D b ≤ n)
include cap

theorem across (u : x ∈ E) (v : y ∈ E) (g : V a x = V a y) (h : l < t) :
    K*radius X cap l x ≤ radius X cap t y :=
  c.compare p u v g (gap cap h)

theorem along (m : z ∈ E) (h : l < t) :
    K*radius X cap l z ≤ radius X cap t z :=
  c.across p cap (a:=false) m m rfl h

end Columns

end
end Voronoi.RankRows
