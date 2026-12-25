import Voronoi.LocalPanels.Chart

/-!
# Paying for a graph covered by separate charts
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

theorem Covered.bound [Fintype γ] {Y : Fin (LocalForks.length k) → γ × γ → R3}
    (a : Covered E L Y s σ M k) : Cheap E (LocalForks.price M k) := by
  let ρ := {V : Finset (γ × γ) // V ⊆ E ∧ Patch V}
  choose b l z d w using fun V : ρ => a V.1 V.2.1 V.2.2
  obtain ⟨W,g⟩ := LocalAdvice.simultaneous S (origins S) (fun V => (w V).ready.windows) b
  refine LocalForks.bound (L:=L) (R:=relation L Y s σ W) (s:=s)
    (fun _ _ _ _ _ _ => total) ?_
  intro V h p
  let x : ρ := ⟨V,h,p⟩
  exact (w x).check (g x)

end
end Voronoi.LocalPanels
