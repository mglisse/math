import Voronoi.FourthGrid.Distances

/-!
# Transferring the packing estimate
-/

namespace Voronoi.FourthGrid

open Finset Exponent.Spatial Exponent.Count Endpoint LocalRings Towers Tier
open scoped Classical
noncomputable section

variable {E α ι Z β : Type} [MetricSpace E] {S : Finset E}
variable {a c G K : ℝ} {D L b C h m : ℕ} {x y : E}
variable {A : α × α → Finset ι} {p : α → ι → E}

theorem diameter (T : Finset (Space E)) :
    width T ^ 4 ≤ width (T.image point.symm) := by
  let d := width (T.image point.symm)
  have pd : 0 ≤ d := nonneg _
  have pr : 0 ≤ root d := Real.rpow_nonneg pd _
  have cmp : width T ≤ root d := by
    refine width_le pr ?_
    intro x u y v
    rw [le dist_nonneg pr,power pd,undo]
    exact dist_le (mem_image_of_mem point.symm u) (mem_image_of_mem point.symm v)
  exact (pow_le_pow_left₀ (nonneg _) cmp 4).trans_eq (power pd)

theorem packing (p : Packing E (64*K^4) D) :
    Packing (Space E) K D := by
  intro l a pa x T inside sep
  rw [← card_image_of_injective T point.symm.injective]
  refine p l (a^4/64) (by positivity) (point.symm x) _ ?_ ?_
  · intro y h
    obtain ⟨z,m,rfl⟩ := mem_image.mp h
    rw [← undo]
    exact (pow_le_pow_left₀ dist_nonneg (inside z m) 4).trans_eq (by ring)
  intro U sub card
  obtain ⟨V,l,rfl⟩ := subset_image_iff.mp sub
  rw [card_image_of_injective _ point.symm.injective] at card
  linarith only [diameter V,pow_le_pow_left₀ pa.le (sep V l card) 4]

end
end Voronoi.FourthGrid
