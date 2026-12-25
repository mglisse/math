import Voronoi.ThinSamples.Reduce
import Voronoi.DiameterRows.Build

/-!
# All contacts separated by a fixed fraction of the contact diameter
-/

namespace Voronoi.SeparatedRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {d : ℕ} {τ : ℝ}

def Separated (S : Sample R3 χ) (τ : ℝ) :=
  ∀ ⦃i x y⦄, S.Hit i x y → τ*S.d i ≤ dist (S.Q i x) (S.Q i y)

theorem sub (d : ℕ) (τ : ℝ) :
    NamedPrice.Hereditary (d:=d) (fun S => Separated S τ) :=
  fun _ v _ m _ _ _ e => v ⟨m e.mem,e.left,e.right,e.ne⟩

theorem face (d : ℕ) (τ : ℝ) :
    ThinSamples.Invariant (d:=d) (fun S => Separated S τ) := by
  intro S u N i x y m
  rw [Bundle.orient_Q,Bundle.orient_Q]
  exact u ⟨m.mem,m.left,m.right,m.ne⟩

end
end Voronoi.SeparatedRows
