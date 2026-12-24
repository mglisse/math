import Voronoi.Routes.Angles

/-!
# Choosing the spatial net once for all input sizes
-/

namespace Voronoi.Routes

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ℕ → Compass.Settings p}

structure Controlled (s : ℕ → Compass.Settings p) : Prop where
  rows : Tier.Rate .height 1 (fun h => (s h).rows)
  fee : Tier.Rate .height 2 (fun h => (s h).fee h)
  boxes : Tier.Rate .height 0 (fun h => (s h).D)

theorem settings (p : Plot.Parameters χ) (z : Tier.Rate .height 0 p.angles.labels) :
    ∃ s : ℕ → Compass.Settings p, Controlled s := by
  obtain ⟨l,g,q,v,t⟩ := angles p.angles z p.units.pos p.units.low
  let R := max (10^30) (10^30/p.ε)
  obtain ⟨D,r⟩ := Spatial.packing (R3 × ℝ) (64*Horizon.gap R+2)
  exact ⟨fun h => ⟨l h,g h,(t h).1,(t h).2,R,le_max_left ..,
    (div_le_iff₀' p.units.pe).mp (le_max_right ..),D,r⟩,q,v,.const D⟩

end
end Voronoi.Routes
