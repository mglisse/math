import Voronoi.FourthGrid.Test

/-!
# Keeping the prescribed traversal as the order at every label
-/

namespace Voronoi.FourthGrid

open Finset Exponent.Spatial Exponent.Count Endpoint LocalRings Towers Tier
open scoped Classical
noncomputable section

variable {E α ι Z β : Type} [MetricSpace E] {S : Finset E}
variable {a c G K : ℝ} {D L b C h m : ℕ} {x y : E}
variable {A : α × α → Finset ι} {p : α → ι → E}

variable [Fintype ι] [LinearOrder ι]
variable {F : Anchors.Grid S} {w : E → ℕ} {u : ι → E}

def book (α : Type) (z : Anchors.Ranks F 0 w) (mem : ∀ i, u i ∈ S)
    (ord : StrictMono (w ∘ u)) : Grid (fun (_ : α) i => point (u i)) where
  S := S.image point
  root := net F
  mem _ i := mem_image_of_mem point (mem i)
  distinct _ := point.injective.comp (fun i j e => ord.injective (congrArg w e))
  clock _ := Equiv.refl _
  between := by
    intro x i j k l r t a
    apply congrArg point
    exact z.between t (Nat.zero_le _) _ (mem i) _ (mem j) _ (mem k)
      (ord.monotone l) (ord.monotone r) (point.injective a)

omit [Fintype ι] [LinearOrder ι] in
theorem common (α : Type) (u : ι → E) (A : α × α → Finset ι) :
    Comparable (fun _ i => u i) A 1 := by
  intro x y i j _ _
  rw [one_mul]

end
end Voronoi.FourthGrid
