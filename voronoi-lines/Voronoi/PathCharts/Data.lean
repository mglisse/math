import Voronoi.PathScales.Labels
import Voronoi.LongStars.Constant
import Voronoi.Soft.Count
import Voronoi.SeparatedRows.Samples

/-!
# A cluster with the direction and normal comparisons kept
-/

namespace Voronoi.PathCharts

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Soft
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {a t a₀ t₀ : Finset S.label → ℝ} {D₀ : S.label → Prop}
variable {p : LongStars.Setup d (1/20) R η}
variable {Φ : DiameterRows.Scheme d}

def Framed (K η B ξ : ℝ) (S : Sample R3 (some d)) :=
  ∃ D₀ a t, Chart S D₀ a t K η 1 B ∧ Group S ξ 0 a t

theorem sub (d : ℕ) (K η B ξ : ℝ) :
    NamedPrice.Hereditary (d:=d) (Framed K η B ξ) := by
  rintro S ⟨D₀,a,t,p,g⟩ I s
  exact ⟨D₀,a,t,p.sub s,g.sub s⟩

theorem patches_sub (d : ℕ) (K η B : ℝ) :
    NamedPrice.Hereditary (d:=d) (Patches K η B) := by
  rintro S ⟨D₀,a,t,p,g⟩ I s
  exact ⟨D₀,a,t,p.sub s,g.sub s⟩

theorem face (d : ℕ) (K η B : ℝ) :
    ThinSamples.Invariant (d:=d) (Patches K η B) := by
  rintro S ⟨D₀,a,t,p,g⟩ N
  exact ⟨D₀,a,t,p.face N,g.face N⟩

end
end Voronoi.PathCharts
