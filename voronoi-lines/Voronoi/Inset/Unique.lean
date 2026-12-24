import Voronoi.Inset.Other

/-!
# The same alternation controls distinct names of one pair
-/

namespace Voronoi.Inset

open Finset Tickets
open scoped Classical
noncomputable section

variable {ι α κ τ : Type} [LinearOrder τ]
variable {I : Finset ι} {e : ι → α × α} {k : ι → κ} {p q : ι → τ}
variable {i j : ι} {b n D : ℕ}


theorem Between.unique (t : Between I p q e k) (v : Tickets.Unique I q e k b) :
    Tickets.Unique I p e k (2*b) := by
  intro r s x a c u w h
  apply v (fun i => r (even i)) (fun i => s (even i)) x a c (fun _ => u _) (fun _ => w _)
  intro i j o
  have b := h _ _ (order i)
  have f : q (r (even i)) ≤ p (r (odd i)) :=
    t.high (u _).1 (u _).1 ((u _).2.1.trans (u _).2.1.symm) ((u _).2.2.trans (u _).2.2.symm)
      ((le_max_left ..).trans_lt (b.trans_le (min_le_left ..)))
  have g : q (s (even i)) ≤ p (s (odd i)) :=
    t.high (w _).1 (w _).1 ((w _).2.1.trans (w _).2.1.symm) ((w _).2.2.trans (w _).2.2.symm)
      ((le_max_right ..).trans_lt (b.trans_le (min_le_right ..)))
  exact (max_le_max f g).trans_lt ((h _ _ (skip o)).trans_le
    (min_le_min (t.low _ (u _).1) (t.low _ (w _).1)))

end
end Voronoi.Inset
