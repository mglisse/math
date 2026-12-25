import Voronoi.ThinSamples.Wide

/-!
# A reusable reduction from narrow framed samples to arbitrary samples
-/

namespace Voronoi.ThinSamples

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {P : Sample R3 (some d) → Prop} {D₀ : DiameterRows.Scheme d}
variable {a t : Finset S.label → ℝ}

theorem reduce (D₀ : DiameterRows.Scheme d) (pz : 0 < z)
    (sub : NamedPrice.Hereditary P) (face : Invariant P)
    (cost : ∀ {c : ℝ}, 0 < c → c ≤ z →
      Guard.Bound (fun S => P S ∧ Framed D₀ c S) (Rate .height 1)) :
    Guard.Bound P (Rate .height 1) := by
  let c := min (min z D₀.c) (min (1/1000) (1/EqualBoxes.floor D₀))
  have pf := zero_lt_one.trans_le (EqualBoxes.floor_pos D₀)
  have pd := D₀.reset.size.pos
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨l,u⟩ := le_min_iff.mp (show c ≤ min z D₀.c from min_le_left ..)
  obtain ⟨t,a⟩ := le_min_iff.mp (show c ≤ min (1/1000) (1/EqualBoxes.floor D₀) from min_le_right ..)
  obtain ⟨ε,η,R,p⟩ := Setup.make pc (by linarith only [t])
  exact wide pc sub (directions p sub face (frames p u ((le_div_iff₀' pf).mp a) sub (cost pc l)))

theorem price (D₀ : DiameterRows.Scheme d) (pz : 0 < z)
    (sub : NamedPrice.Hereditary P) (face : Invariant P) (g : 1 ≤ G) (pk : 0 < K)
    (cost : ∀ {c : ℝ}, 0 < c → c ≤ z →
      NamedPrice.Trapped (fun S => P S ∧ Framed D₀ c S) K G) :
    Guard.Bound P (Rate .height 1) := by
  apply reduce D₀ pz sub face
  intro c pc u
  exact NamedPrice.price D₀ g pk (Framed.and sub D₀ c) (fun _ m => m.2.1) (cost pc u)

end
end Voronoi.ThinSamples
