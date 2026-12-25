import Voronoi.LocalAdvice.Layout
import Voronoi.LocalForks.Price
import Voronoi.Vane.Aim
import Voronoi.Kite.Table

/-!
# The comparison shared by different patches of a graph
-/

namespace Voronoi.LocalPanels

open Finset Exponent Exponent.Nearest Departure Arena Reach Timeline Endpoint LocalForks
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {γ : Type}
variable {E V : Finset (γ × γ)} {L : γ → S.label} {M k n m : ℕ}
variable {s : Bool} {A B C D : γ × γ} {f : Frame R3} {l z : Fin n → ℝ}
variable {σ : ℝ} {Y : Fin n → γ × γ → R3} {d : Fin n → γ × γ → ℝ}
variable {W : S.label → Site R3}

/-- Either endpoint observation can be used to settle the comparison.
The side s specifies the two labels to compare. -/
def relation (L : γ → S.label) (Y : Fin n → γ × γ → R3) (s : Bool) (σ : ℝ)
    (W : S.label → Site R3) (i : Fin n) (A C : γ × γ) :=
  ∃ e, (e = A ∨ e = C) ∧
    LocalAdvice.readAt W σ (Y i e) (L (side s A)) ≤
      LocalAdvice.readAt W σ (Y i e) (L (side s C))

theorem total {i : Fin n} : relation L Y s σ W i A C ∨ relation L Y s σ W i C A :=
  (le_total _ _).imp (fun h => ⟨A,.inl rfl,h⟩) (fun h => ⟨A,.inr rfl,h⟩)

theorem aligned (w : Vane.Ready V f l z (Kite.left S L) (Kite.right S L) Y d)
    (a : LocalAdvice.Fits S f l z (origins S) W) (p : A ∈ V) (s : Bool) (i : Fin n) :
    Aligned f (l i) (W (L (side s A))) := by
  apply a.keeps
  cases s
  · exact (w.pair i A p).1
  exact (w.pair i A p).2

theorem compared (w : Vane.Ready V f l z (Kite.left S L) (Kite.right S L) Y d)
    (a : LocalAdvice.Fits S f l z (origins S) W) (sg : |σ| = 1) :
    Compared V L s (relation L Y s σ W) (signed σ (Axial.stat f W l)) := by
  intro A h C g _
  apply (LocalAdvice.consistent w.windows (aligned w a h s) (aligned w a g s) sg).imp
  rintro i p ⟨e,z,q⟩
  have t : e ∈ V := z.elim (fun r => r.symm ▸ h) (fun r => r.symm ▸ g)
  exact p _ _ (w.here i e t) q

end
end Voronoi.LocalPanels
