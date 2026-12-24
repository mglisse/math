import Voronoi.AxisTests.Partition

/-!
# The entire off-axis test
-/

namespace Voronoi.AxisTests

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Trials
variable {τ : ℝ}

theorem away (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap : 2*C ≤ (P.atQ 0).δ*H)
    (pc : 0 < c) (low : c ≤ 1/100) : Plain μ (χ:=χ) (OffAxis C H c) := by
  let p := P.atQ 0
  let k := 1/(100*C)
  let η := min (p.δ*c) (1/4)
  have pC : 0 < C := by linarith only [big]
  have pk : 0 < k := by unfold k; positivity
  have sk : k ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [big])
  have rate : 100*C*k = 1 := mul_div_cancel₀ _ (by positivity)
  have hp := p.pos
  have pos : 0 < η := by unfold η; positivity
  have size : η ≤ 1/4 := min_le_right _ _
  obtain ⟨t⟩ := Geometry.mixed (χ:=χ) big pc low pos size
  exact patch pC pc pk (far pv pz big large hcap pc pk sk rate
    (min_le_left _ _) (by linarith only [size]) t)

end
end Voronoi.AxisTests
