import Voronoi.Launch.Words

/-!
# One choice of scale ratios for all the tests
-/

namespace Voronoi.Launch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ∀ h, Climb.Setup p (V h)}

structure Controlled (s : ∀ h, Climb.Setup p (V h)) (D : ℕ) : Prop where
  steps : Tier.Rate .height 1 (fun h => (s h).steps)
  fee : Tier.Rate .height 2 (fun h => (s h).fee h)
  boxes : Tier.Rate .height 0 (fun h => (s h).count)
  pack : ∀ h, Spatial.Packing (R3 × ℝ) (64*Horizon.gap (s h).ratio+2) D

theorem setup (p : Plot.Parameters χ) (V : ℕ → Motion χ) (z : Tier.Rate .height 0 p.angles.labels) :
    ∃ (s : ∀ h, Climb.Setup p (V h)) (D : ℕ), Controlled s D := by
  obtain ⟨l,g,q,v,t⟩ := Routes.angles p.angles z p.units.pos p.units.low
  let R := max (10^30) (20200/(p.ε/100000))
  obtain ⟨D,r⟩ := Spatial.packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2)
  obtain ⟨m,d⟩ := Spatial.packing (R3 × ℝ) (64*Horizon.gap R+2)
  have pe := p.units.pe
  have b := (div_le_iff₀' (by positivity : 0 < p.ε/100000)).mp (le_max_right (10^30) _ :
    20200/(p.ε/100000) ≤ R)
  exact ⟨fun h => ⟨l h,g h,(t h).1,(t h).2,R,le_max_left ..,
    lt_of_lt_of_le (by norm_num) b,D,r⟩,m,q,v,.const D,fun _ => d⟩

end
end Voronoi.Launch
