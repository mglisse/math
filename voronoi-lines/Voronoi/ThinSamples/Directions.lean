import Voronoi.ThinSamples.Frames

/-!
# Passing to coherent directions does not change the feet
-/

namespace Voronoi.ThinSamples

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {P : Sample R3 (some d) → Prop} {D₀ : DiameterRows.Scheme d}
variable {a t : Finset S.label → ℝ}

theorem directions (p : Setup c ε η R) (her : NamedPrice.Hereditary P)
    (face : Invariant P)
    (bound : Guard.Bound (fun S => P S ∧ Directed c S) (Rate .height 1)) :
    Guard.Bound (fun S => P S ∧ Narrow c S) (Rate .height 1) := by
  obtain ⟨K,r⟩ := direction_cost (χ:=some d) p.pos p.cap
  obtain ⟨f,s,h⟩ := bound
  refine ⟨_,(Rate.const K).mul s,r (f:=f) h ?_⟩
  rintro S ⟨w,a,t,m,u⟩
  refine ⟨a,t,m,u,?_⟩
  intro I sub N _ _ dir v
  exact ⟨face _ (her _ w _ sub) N,a,t,(m.sub sub).face N,fun _ mi => u _ (sub mi),dir,v⟩

end
end Voronoi.ThinSamples
