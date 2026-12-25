import Voronoi.PathCharts.Faces

/-!
# Removing the frame by partitioning directions and normals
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

theorem narrow (d : ℕ) (g : PinnedRadii.Boost (1/20) B A H R D 1000000)
    (b : Soft.Parameters K B η) :
    Guard.Bound (χ:=some d) (Patches K η B) (Rate .height 1) := by
  obtain ⟨Φ⟩ := DiameterRows.build d
  obtain ⟨p⟩ := LongStars.setup d g.pc b.pe R
  obtain ⟨z,pz,s⟩ := LongStars.enough p g b.pe b.le
  have ps : 0 < Soft.scale B := by unfold Soft.scale; have := b.pb; positivity
  have pk : 0 < min z (1/Soft.scale B) := by positivity
  apply ThinSamples.reduce Φ pk (patches_sub d K η B) (face d K η B)
  intro ξ _ l
  obtain ⟨u,v⟩ := le_min_iff.mp l
  obtain ⟨f,w,c⟩ := faces (s u) b ((le_div_iff₀' ps).mp v)
  exact ⟨f,w,fun S h => c S (merged h.1 h.2)⟩

end
end Voronoi.PathCharts
