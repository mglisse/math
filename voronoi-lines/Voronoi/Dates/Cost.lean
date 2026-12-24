import Voronoi.Dates.Draw

/-!
# Allowing the same length budget on the outer and inner tests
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

theorem stages (v : Current.Profile μ V) (t : Rate μ 1 x) :
    Rate μ 1 (fun h => Tandem.steps (V h) (x h)) :=
  ((Rate.const 2).mul (v.need.rise.add t)).add (.const 1)

theorem charge (v : Current.Profile μ V) (t : Rate μ 1 x) (c : Rate μ 2 f) :
    Rate μ 2 (fun h => Tandem.charge (V h) (x h) f h) :=
  (((stages v t).exp 2).mul ((v.cap _).add c)).density

end
end Voronoi.Dates
