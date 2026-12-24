import Voronoi.Tandem.Groups

/-!
# Paying once for the two spatial tests
-/

namespace Voronoi.Tandem

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Ribbon Tier
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label}
variable {E F : Type} {T : R3 → E} {u : Finset S.label → E}
variable {w : Finset S.label → ℝ} {a b m n C L : ℕ} {R K J : ℝ} {f g x y : ℕ → ℕ}
variable {V : ℕ → Motion χ} {Q : Sample R3 χ → Prop}

theorem steps_cost (v : Current.Profile μ V) (t : Rate μ 0 x) :
    Rate μ 0 (fun h => steps (V h) (x h)) :=
  ((Rate.const 2).mul (v.need.add t)).add (.const 1)

theorem charge_cost (v : Current.Profile μ V) (t : Rate μ 0 x) (c : Rate μ 2 f) :
    Rate μ 2 (fun h => charge (V h) (x h) f h) :=
  (((steps_cost v t).exp 2).rise.mul ((v.cap _).add c)).density

end
end Voronoi.Tandem
