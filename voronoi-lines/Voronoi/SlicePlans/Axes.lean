import Voronoi.SlidePrice.Graph
import Voronoi.ParallelPlanes.Avoid

/-!
# One horizontal direction for all the local planes
-/

namespace Voronoi.SlicePlans

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {α : Type} {δ : α → S.label}
variable {E T : Finset (α × α)} {e g z : α × α}
variable {L H : α × α → Fin b → ℝ} {B : Fin b → α × α → ℝ}
variable {D : α × α → Fin b → Finset S.label} {t : Fin b}
variable {f : View}

theorem horizontal {ι : Type} [Fintype ι] (v : ‖N‖ = 1) (Z : ι → ℝ)
    (u : ∀ i, ParallelPlanes.Apart S N (Z i)) :
    ∃ f : View, f.U = N ∧ ∀ t, Function.Injective (fun i => (f.loc (S.L i) (Z t)).re) := by
  let w := Fintype.equivFin ι
  obtain ⟨f,e,m⟩ := View.separated (A:=S.L) v (Z ∘ w.symm) (fun j => u _)
  exact ⟨f,e,fun t => by simpa using m (w t)⟩

theorem axes [Fintype α] (v : ‖N‖ = 1)
    (u : ∀ t z, ParallelPlanes.Apart S N (B t z)) :
    ∃ f : View, f.U = N ∧
      ∀ t z, Function.Injective (fun i => (f.loc (S.L i) (B t z)).re) := by
  obtain ⟨f,e,m⟩ := horizontal (S:=S) v (Function.uncurry B) (fun _ => u _ _)
  exact ⟨f,e,fun t z => m (t,z)⟩

end
end Voronoi.SlicePlans
