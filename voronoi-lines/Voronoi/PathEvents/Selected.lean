import Voronoi.PathEvents.Every

/-!
# Separating the times read inside the paths
-/

namespace Voronoi.PathEvents

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {ι κ α : Type} [LinearOrder ι] [LinearOrder κ]
variable {T U : Finset ι} {B : α × α → Finset ι} {D : α × α → Finset κ}
variable {v : ι → κ} {m n h : ℕ}

variable {r : ι → κ}

structure Inside (T : Finset ι) (v r : ι → κ) : Prop where
  right : ∀ i ∈ T, r i ≤ v i
  step : ∀ i ∈ T, ∀ j ∈ T, i < j → v i < r j

theorem Inside.mono (a : Inside T v r) : StrictMonoOn r T :=
  fun i x j y e => (a.right i x).trans_lt (a.step i x j y e)

theorem Inside.move (a : Inside T v r) (b : Monotone v) (sub : U ⊆ T)
    (g : Gaps T U) {P : Finset ι} (h : Separated T P) :
    Separated (U.image r) (P.image v) := by
  intro x m y n l
  obtain ⟨i,u,rfl⟩ := mem_image.mp m
  obtain ⟨j,w,rfl⟩ := mem_image.mp n
  have t := (a.mono.lt_iff_lt (sub u) (sub w)).mp l
  obtain ⟨k,d,e,f⟩ := g i u j w t
  obtain ⟨z,p,q,s⟩ := h i (sub u) k d e
  exact ⟨v z,mem_image_of_mem v p,(a.right _ (sub u)).trans (b q),
    (b s).trans (a.step k d j (sub w) f).le⟩

end
end Voronoi.PathEvents
