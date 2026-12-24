import Voronoi.Pricing.Control

/-!
# The price of paths with one unchanged chain
-/

namespace Voronoi.Pricing

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {a b c d k h n m j i r s t : ℕ}

theorem scaleD : Small (fun x => x.D*2) := packing.mul (.const 2)

theorem branches : Small (fun x => (x.D*2)^2) := scaleD.pow 2

theorem once {L : Data → ℕ} (a : Paid L) :
    Paid (fun x => unitCost x.D x.b x.j (L x)) := by
  have v := scaleD.add (.const 3)
  exact (previous.add (previous.mul a)).mul (v.add v).charge

theorem invoice : Paid (fun x => charge x.D x.b (moment x.b x.r) x.r x.h x.j) :=
  once ((Charge.const 2).add ((Charge.const 2).mul rank))

theorem paths : Paid (fun x => perPath x.D x.b (moment x.b x.r) x.r x.h x.j) :=
  (once (.const 2)).mul ((Charge.const 1).add invoice)

theorem trees : Paid (fun x => treeCost x.D x.b (moment x.b x.r) x.r x.h x.j) :=
  Charge.series branches.charge paths scaleD

theorem levels : Small (fun x => 2 * Agreement.need x.r x.b + 1) :=
  ((Poly.const 2).mul (need_poly intervals steps)).add (.const 1)

end
end Voronoi.Pricing
