import Voronoi.Dates.Cost

/-!
# Two successive spatial tests of equal strength
-/

namespace Voronoi.Dates

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section


open Nearest Budget Orders Short Transverse Ribbon Tier Tandem
variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label}
variable {E F : Type} {T : R3 → E} {u : Finset S.label → E}
variable {w : Finset S.label → ℝ} {a b m n C L : ℕ} {R K J : ℝ} {f g x y : ℕ → ℕ}
variable {V : ℕ → Motion χ} {Q : Sample R3 χ → Prop}

theorem spatial (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (v : Current.Profile μ V) (m : ℕ) (t : Rate μ 1 x) (l : Rate μ 1 y)
    (outer : Rate μ 2 f) (inner : Rate μ 2 g)
    (plan : ∀ S, Q S → ∃ T : R3 → E, ∃ w,
      Plan S T w F (x (levels S.n)) (y (levels S.n)) m R J f (g (levels S.n))) :
    Guard.Bound Q (Rate μ 2) := by
  obtain ⟨B,pack⟩ := Spatial.packing (E × ℝ) 4000
  have two : 1 ≤ max (Tandem.gap R) J := (one_le_two.trans (Tandem.large R)).trans (le_max_left ..)
  have size := (l.add (.const 1)).add (stages v t)
  have price := (charge v t outer).maximum inner
  refine (Tandem.draw ((E × ℝ) × F) m two size price).partition (B*2+1) ?_
  intro S h
  obtain ⟨T,w,p⟩ := plan S h
  exact p.groups (V (levels S.n)) pack

end
end Voronoi.Dates
