import Voronoi.HighBlocks.Transfer
import Voronoi.Exposure.Geometry

/-!
# Uniform test for separated projections at high centers
-/

namespace Voronoi.HighBlocks

open Finset Exponent Exponent.Count Exponent.Nearest Set Exposure Height Tall Metric
open scoped Classical
noncomputable section

variable {d q n b m D k : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {δ γ ξ K H M R B : ℝ} {N W Q T : R3}

structure Test (d : ℕ) (K γ ξ B : ℝ) (n : ℕ) : Prop where
  pos : 0 < ξ
  small : 4*ξ ≤ γ
  steps : 1 ≤ n
  rise : 1 ≤ B
  block : ∀ {S : Sample R3 (some d)} {N W Q T : R3} {G : TestGraph S 0},
    Band S N K → 2*γ ≤ ‖Q-T‖ → ∀ {A : Series S (S.Z N) n B},
    Cluster A G W Q T ξ → SixEdges.Blocks G

theorem uniform (d : ℕ) (big : 1 ≤ K) (pg : 0 < γ) (gc : γ ≤ 1/16) :
    ∃ ξ B n, Test d K γ ξ B n := by
  obtain ⟨m,D,cuts⟩ := RealAlgebra.Context.high 0
  obtain ⟨ξ,px,prec⟩ := TallBlocks.fine (2*K) pg gc (Log.defects 0 D+1)
  obtain ⟨M,R,r⟩ := Tall.ratios (2*K) px
  have pm : 1 ≤ M := by linarith only [r.expand]
  have z : 1 ≤ 2*K := by linarith
  have pr : 1 ≤ R := z.trans (r.large z)
  exact ⟨ξ,M*R,m+loss d (cap 0)+1+2,px,prec.1,by omega,one_le_mul_of_one_le_of_one_le pm pr,
    fun {_ _ _ _ _ _} a h {_} w => transfer a Frame.euclidean cuts prec r h w⟩

end
end Voronoi.HighBlocks
