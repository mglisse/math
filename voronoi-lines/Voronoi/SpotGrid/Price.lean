import Voronoi.SpotGrid.Ranks

/-!
# A single exponential budget for the contact order
-/

namespace Voronoi.SpotGrid

open Finset Exponent Exponent.Spatial Exponent.Count Anchors Orders.Space FourthGrid
open scoped Classical
noncomputable section

variable {E α ι : Type} [MetricSpace E] {S : Finset E}
variable {f : Anchors.Grid S} {x y z : E} {t s D b C h m : ℕ}
variable {w : E → ℕ} {u : ι → E} {flags : ℕ → E → Bool}
variable {G : ℝ} {A : α × α → Finset ι} {U : Finset (α × α)}

variable [Fintype α] [Fintype ι] [LinearOrder ι] [Nonempty ι]
variable {a : s < 4}

theorem budget (z : Compatible (Spots.parts f a flags) 0 w) (mem : ∀ i, u i ∈ S)
    (ord : StrictMono (w ∘ u)) (size : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    (sub : ∀ e, (A e).Nonempty → e ∈ U) (o : 1 ≤ G)
    (pack : Packing E (64*(64*(8*1+2)^4)^4) D)
    (pk : Packing E (64*(64*(8*(1*G)+2)^4)^4) m) (pb : 0 < b)
    (cost : LocalRings.Geometric (fun _ i => u i) A (D*2) b C G) :
    Rounding.Budget A (fee D m b h * U.card) (fee D m b h * C) := by
  refine FourthGrid.budget (u:=point ∘ u) (ranks z) (fun i => mem_image_of_mem point (mem i))
    ?_ size card sub o (packing pack) (packing pk) pb (test o cost)
  simpa only [Function.comp_def,Equiv.symm_apply_apply] using ord

end
end Voronoi.SpotGrid
