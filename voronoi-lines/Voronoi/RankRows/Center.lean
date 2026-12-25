import Voronoi.RankRows.First

/-!
# The first sampled radius controls the distance between the two centers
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

theorem centers (u : x ∈ E) (v : y ∈ E) (g : V a x = V a y) (l : Fin (b+1)) :
    dist (O x) (O y) ≤ (2*H+4)*radius X cap l x := by
  obtain ⟨i,P,le,r,s⟩ := c.inside p cap u v g l
  have bound (z : Z) (m : z ∈ E) (l₀ : P < X i z) :
      dist P.center (O z) ≤ (H+2)*radius X cap l x := by
    have d : dist P.center (X i z).center ≤ 2*P.radius := Node.close l₀.le
    have a : (X i z).radius ≤ radius X cap l x :=
      (f.strict (Node.ht l₀)).le.trans le
    linarith only [c.near i z m,le,d,dist_triangle P.center (X i z).center (O z),
      mul_le_mul_of_nonneg_left a (zero_le_one.trans p.near)]
  linarith only [dist_triangle_left (O x) (O y) P.center,bound x u r,bound y v s]

end Columns

end
end Voronoi.RankRows
