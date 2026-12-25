import Voronoi.StationRules.Frames

/-!
# Passing to a cap of site directions
-/

namespace Voronoi.StationRules

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}

open Travel.Rules

theorem thin (p : Setup c ε η R)
    (bound : Guard.Bound (χ:=some d) (Directed R₀ c) (Rate .height 1)) :
    Guard.Bound (χ:=some d) (fun S => ∃ a t, Thin R₀ S c a t) (Rate .height 1) := by
  obtain ⟨K,r⟩ := direction_cost (χ:=some d) p.pos p.cap
  obtain ⟨f,s,h⟩ := bound
  refine ⟨_,(Rate.const K).mul s,r (f:=f) h ?_⟩
  rintro S ⟨a,t,h⟩
  refine ⟨a,t,h.toMeasurements,h.small,?_⟩
  intro I sub N e near d v
  refine ⟨a,t,⟨(h.toMeasurements.sub sub).face N,h.test.sub sub,
    fun _ m => h.small _ (sub m)⟩,d,v,N,e,?_⟩
  intro i m x k
  let V := ((S.L x).face N).u
  change 3 ≤ 4*inner ℝ N V
  have z := real_inner_le_norm N (N-V)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,e,norm_sub_rev] at z
  have w : ‖V-N‖ ≤ c/2 := near i m x k
  linarith only [w,z,p.tiny]

end
end Voronoi.StationRules
