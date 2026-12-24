import Voronoi.Receipts.Radius

/-!
# Rate μ of a variable number of branches
-/

namespace Voronoi.Receipts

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
open TwoScales

theorem toll (F : ℕ) (b : Rate μ 1 x) (d : Rate μ 2 f) (p : Rate μ 2 g) :
    Rate μ 2 (fun h => Branches.toll (x h) h (f h) F (g h)) := by
  have r := Tier.price ((Rate.const 2).mul b) .var
  have c := (Rate.const 16).mul ((Rate.const 4).mul (r.add (.const 1)))
  have s := (Rate.const 4).mul (((Rate.const 4).mul (r.mul d)).add (.const 4))
  exact (((c.add c).mul (.const (2*(F+1)))).mul (p.add (.const 1))).mul
    (((Rate.const 4).mul (((Rate.const 2).mul s).add (.const 1))).pow 2)

end
end Voronoi.Receipts
