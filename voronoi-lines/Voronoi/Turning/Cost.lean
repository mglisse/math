import Voronoi.AxisTests.Exposed
import Voronoi.Banded.Compose

/-!
# Counting groups in an order followed by a band test
-/

namespace Voronoi.Turning

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Endpoint Timeline ContactOrder Banded Banded.Plan.Trial
variable {L D : ℕ}

theorem extra_cost (s : Rate μ 1 x) : Rate μ 1 (fun h => extra (x h)) :=
  ((Rate.const (Fintype.card Bool)).mul s).add (.const 1)

theorem cost_bound (L n : ℕ) (s : Rate μ 1 x) (t : Rate μ 2 f) (p : Rate μ 2 g) :
    Rate μ 2 (fun h => cost L (f h) (g h) n (x h)) :=
  (p.mul (.const _)).add ((((Rate.const L).mul t).mul
    ((Rate.const 2).mul ((extra_cost s).exp (Fintype.card Bool)))).mul (.const _))

end
end Voronoi.Turning
