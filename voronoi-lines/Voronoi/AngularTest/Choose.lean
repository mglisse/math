import Voronoi.AngularTest.Settings

/-!
# Choosing all constants before the aspect cutoff
-/

namespace Voronoi.AngularTest

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}

theorem choose (P : Angles χ) (g : Departure.Gauge) (v : Departure.Net g) :
    ∃ p : Plot.Parameters χ, p.angles = P ∧ Nonempty (Test p) := by
  let c := min (g.ε/4) (min (1/10^8) (min ((P.atQ 0).δ/100) (1/Rising.base P)))
  have hb := Rising.positive P
  have hc : 0 < c := by
    have := g.pos
    have := (P.atQ 0).pos
    unfold c
    positivity
  have a : c ≤ g.ε/4 := min_le_left ..
  have b : c ≤ 1/10^8 := (min_le_right ..).trans (min_le_left ..)
  have f : c ≤ (P.atQ 0).δ/100 := (min_le_right ..).trans
    ((min_le_right ..).trans (min_le_left ..))
  have k : Rising.base P * c ≤ 1 := (le_div_iff₀' hb).mp
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨ε,η,J,d⟩ := Setup.make hc (by linarith only [b])
  let J' := max J (10^16)
  have big : 10^16 ≤ J' := le_max_right ..
  have w : Setup c ε η J' := { d with
    band := d.band.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (mul_self_nonneg _)) }
  have m : Rising.Units P c ε η J' 1 := ⟨w,le_rfl,by linarith only [f],
    by linarith only [big],by linarith only [big],by linarith only [b],by rwa [mul_one]⟩
  let A := max (max (10^10) (100/c)) (max (100*(P.atQ 0).K) (10000*g.K))
  let D := max (10^30) (1000*(Ticks.tick (10^13*A)+1))
  let p : Plot.Parameters χ := ⟨P,c,J',ε,η,m,big,D,le_max_left ..⟩
  refine ⟨p,rfl,⟨g,v,show 4*c ≤ g.ε by linarith only [a],A,le_max_of_le_left (le_max_left ..),
    (div_le_iff₀ hc).mp (le_max_of_le_left (le_max_right ..)),le_max_of_le_right (le_max_left ..),
    le_max_of_le_right (le_max_right ..),?_⟩⟩
  apply (Ticks.upper _).le.trans
  change _ ≤ Ticks.pow16 (D/1000)
  apply Ticks.grow
  unfold D
  omega

end
end Voronoi.AngularTest
