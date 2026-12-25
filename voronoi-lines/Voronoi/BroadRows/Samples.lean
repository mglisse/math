import Voronoi.BroadRows.Split

/-!
# Any contact at a fixed relative distance from a winning line
-/

namespace Voronoi.BroadRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth Bundle
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {a A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}
variable {χ : Option ℕ}

theorem exposed (d : ℕ) (p : 0 < τ) :
    Guard.Bound (χ:=some d) (fun S => Spread S τ) (Rate .height 1) := by
  obtain ⟨u,v,z⟩ := CourseCount.choose d
  let c := min u (min τ (τ^2)/1000)
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨ε,η,R,cfg,h⟩ := z pc (show c ≤ u from min_le_left ..)
  have g : 1000*c ≤ min τ (τ^2) := by
    linarith only [show c ≤ min τ (τ^2)/1000 from min_le_right ..]
  obtain ⟨m,l⟩ := le_min_iff.mp g
  exact split pc (cap pc (CourseCount.spread cfg h p l (by linarith only [pc,m])))

theorem samples (χ : Option ℕ) (p : 0 < τ) :
    Guard.Bound (χ:=χ) (fun S => Spread S τ) (Rate .height 1) := by
  cases χ with
  | none =>
    obtain ⟨f,v,c⟩ := exposed 0 p
    exact ⟨f,v,fun S h => c (ContactOrder.recorded S) h⟩
  | some d => exact exposed d p

end
end Voronoi.BroadRows
