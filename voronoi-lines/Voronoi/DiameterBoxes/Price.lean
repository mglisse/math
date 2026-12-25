import Voronoi.DiameterBoxes.Combine
import Voronoi.LocalMount.Fees

/-!
# Single exponential cost on a high band with a common cap of normals
-/

namespace Voronoi.DiameterBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel KeyNet Tier Budget DiameterRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c ε η θ : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {F₀ : Finset (Finset S.label)} {A : Scheme d}

variable (A : Scheme d)

theorem poly (m k : ℕ) : Rate .height 0 (length A m k) :=
  (Rate.const (DiameterRows.length A)).add (BoxKeys.poly d m k)

theorem single (m k L : ℕ) : Rate .height 1 (cost A m k L) :=
  (Rate.const (DiameterRows.cost A L)).add (BoxKeys.single d m k L)

theorem price : Guard.Bound (χ:=some d) (Scope A) (Rate .height 1) := by
  obtain ⟨L,u⟩ := LocalMount.price d (R3 × R3)
  obtain ⟨k,⟨N⟩⟩ := Synchrony.net
  obtain ⟨m,paths⟩ := LinearSlice.finite_paths
  obtain ⟨f,r,pay⟩ := u A.high.gap (poly A m k) (single A m k L)
  exact ⟨f,r,fun S v => pay S (combine v N paths _ _)⟩

end
end Voronoi.DiameterBoxes
