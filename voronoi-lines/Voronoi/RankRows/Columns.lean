import Voronoi.RankRows.Steps

/-!
# A separate reference point in each column
-/

namespace Voronoi.RankRows

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {U Z β : Type} [MetricSpace U] {S : Finset U} {f : Levels S}
variable {E W : Finset Z} {x y u v z : Z} {a : Bool} {V : Bool → Z → β}
variable {n m b h D j₀ k₀ : ℕ} {i j : Fin n} {l t : Fin (b+1)}
variable {K H G : ℝ} {w : Node f → ℕ} {O : Z → U} {X : Fin n → Z → Node f}

structure Setup (U : Type) [MetricSpace U] (D : ℕ) (H K : ℝ) : Prop where
  near : 1 ≤ H
  grow : 1 ≤ K
  pack : Packing (U × ℝ) (H*K+2) D

structure Columns (X : Fin n → Z → Node f) (V : Bool → Z → β) (E : Finset Z)
    (w : Node f → ℕ) (O : Z → U) (H : ℝ) : Prop where
  order : Branches.Traversal w
  rows : ∀ a i j, i < j → ∀ u ∈ E, ∀ v ∈ E, V a u = V a v → w (X i u) < w (X j v)
  near : ∀ i, ∀ z ∈ E, dist (X i z).center (O z) ≤ H*(X i z).radius

def two (X : Fin n → Z → Node f) (x y : Z) (i : Fin n) (a : Bool) :=
  if a then X i y else X i x

namespace Columns
variable (c : Columns X V E w O H)
include c

theorem ordered (u : x ∈ E) (v : y ∈ E) (g : V a x = V a y) :
    Strips.Ordered w (two X x y) := by
  intro i j h e z
  cases e <;> cases z
  · exact c.rows a _ _ h x u x u rfl
  · exact c.rows a _ _ h x u y v g
  · exact c.rows a _ _ h y v x u g.symm
  exact c.rows a _ _ h y v y v rfl

end Columns

end
end Voronoi.RankRows
