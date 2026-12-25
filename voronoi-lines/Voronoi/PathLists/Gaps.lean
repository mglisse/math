import Voronoi.CellLists.Cost
import Voronoi.PathGrid.Price

/-!
# Reading a pair at a cell before the end of its path
-/

namespace Voronoi.PathLists

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches CellLists Timeline
open scoped Classical
noncomputable section

variable {E α ι κ ν : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable {I J : Finset ι} {e : ι → α × α} {p q r : ι → Node f} {t : ι → ν}
variable {w w' : Node f → ℕ} {u : κ → Node f} {v : ν → κ}
variable {B : α × α → Finset ν} {ρ : α × α → ν → κ} {a : α × α → ν → Node f}
variable {H : α × α → Node f → Node f → Prop}
variable {b n C D K L h m N F : ℕ} {R : ℝ}

variable [LinearOrder ν]

structure Gaps (w : Node f → ℕ) (u : κ → Node f) (v : ν → κ)
    (ρ : α × α → ν → κ) (a : α × α → ν → Node f)
    (B : α × α → Finset ν) (H : α × α → Node f → Node f → Prop) : Prop where
  read : ∀ l, ∀ i ∈ B l, H l (a l i) (u (ρ l i))
  left : ∀ l, ∀ i ∈ B l, a l i ≤ u (ρ l i)
  right : ∀ l, ∀ i ∈ B l, u (ρ l i) ≤ u (v i)
  next : ∀ l, ∀ i ∈ B l, ∀ j ∈ B l, i < j → w (u (v i)) < w (a l j)

namespace Gaps
variable (g : Gaps w u v ρ a B H) (o : Traversal w)
include g o

theorem same {l : α × α} {i j : ν} {A : Node f}
    (hi : i ∈ B l) (hj : j ∈ B l)
    (p : a l i ≤ A) (q : A ≤ u (ρ l i)) (r : a l j ≤ A) (s : A ≤ u (ρ l j)) :
    i = j := by
  rcases lt_trichotomy i j with x|x|x
  · exact False.elim ((g.next _ _ hi _ hj x).not_ge (o.mono (r.trans (q.trans (g.right _ _ hi)))))
  · exact x
  exact False.elim ((g.next _ _ hj _ hi x).not_ge (o.mono (p.trans (s.trans (g.right _ _ hj)))))

theorem inside [LinearOrder κ] (ord : StrictMono (w ∘ u)) (l) :
    PathEvents.Inside (B l) v (ρ l) :=
  ⟨fun _ h => ord.le_iff_le.mp (o.mono (g.right _ _ h)),fun _ m _ h lt =>
    ord.lt_iff_lt.mp ((g.next _ _ m _ h lt).trans_le (o.mono (g.left _ _ h)))⟩

end Gaps

end
end Voronoi.PathLists
