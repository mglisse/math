import Voronoi.RankRows.Columns

/-!
# Rank comparison between two incident columns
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

/-- If the later order statistic were too small, many traversal rows
would have a large entry in x and a small entry in y. -/
theorem compare (u : x ∈ E) (v : y ∈ E) (g : V a x = V a y) (h : i.val+4*D < j.val) :
    K*f.scale (heights X x (Tuple.sort (heights X x) i)) ≤
      f.scale (heights X y (Tuple.sort (heights X y) j)) := by
  by_contra! no
  obtain ⟨T,m,l⟩ := overlap (heights X x) (heights X y) h
  apply m.not_ge
  refine Strips.crossing (O:=O y) (t:=heights X x (Tuple.sort (heights X x) i))
    c.order (c.ordered u v g) p.near p.grow p.pack ?_ ?_
  · intro j b
    exact ⟨true,c.near j y v,(f.strict.monotone (l j b).2).trans no.le⟩
  exact fun j b => ⟨false,(l j b).1⟩

end Columns

end
end Voronoi.RankRows
