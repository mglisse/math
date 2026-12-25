import Voronoi.TransverseRows.Fixed

/-!
# All constants for the transverse case
-/

namespace Voronoi.TransverseRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

theorem price (D₀ : DiameterRows.Scheme d) (pa : 0 < A) :
    ∃ H, Guard.Bound (χ:=some d)
      (fun S => Nearby.Turning A S ∧ Prepared D₀ H (10^8) S) (Rate .height 1) := by
  obtain ⟨C,pc,g⟩ := TransverseCap.modulus pa
  obtain ⟨η,s⟩ := TransverseCap.Scale.choose pc
  obtain ⟨q,v⟩ := Breadth.loans (χ:=some d) s.pos s.cap (by linarith only [pc] : 0 < 10*C)
  obtain ⟨H,G,b,f,ph,hg,pb,z⟩ := AnchorRows.test d q (PinnedScale.big C) s.pos
  exact ⟨H,fixed D₀ s g le_rfl v (ph.trans hg) pb f z⟩

end
end Voronoi.TransverseRows
