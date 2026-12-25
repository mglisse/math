import Voronoi.PathLists.Gaps

/-!
# One visit per pair and bottom cell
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

def cells (B : α × α → Finset ν) (ρ : α × α → ν → κ) (l : α × α) :=
  (B l).image (ρ l)

theorem support {l : α × α} (z : (cells (entries I e t) ρ l).Nonempty) :
    l ∈ I.image e := by
  obtain ⟨_,m⟩ := z
  obtain ⟨_,h,_⟩ := mem_image.mp m
  obtain ⟨i,u,rfl,_⟩ := mem_entries.mp h
  exact mem_image_of_mem _ u

theorem Gaps.located [LinearOrder ν] [Nonempty ν]
    (g : Gaps w u v ρ a B H) (o : Traversal w) :
    ∃ t₀, PathGrid.Located u (cells B ρ) t₀ H := by
  have pick (l) (i) (m : i ∈ cells B ρ l) : ∃ j ∈ B l, ρ l j = i := mem_image.mp m
  choose! j h y using pick
  refine ⟨fun l i => a l (j l i),?_,?_,?_⟩
  · intro l i m
    have r := g.read _ _ (h l i m)
    rwa [y l i m] at r
  · intro l i m
    have r := g.left _ _ (h l i m)
    rwa [y l i m] at r
  intro l i m k s A p q r t
  have d := g.same o (h l i m) (h l k s) p (by rwa [y l i m]) r (by rwa [y l k s])
  exact (y l i m).symm.trans ((congrArg (ρ l) d).trans (y l k s))

end
end Voronoi.PathLists
