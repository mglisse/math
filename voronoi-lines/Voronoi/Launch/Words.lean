import Voronoi.Launch.Fees

/-!
# Choosing a common word in the test at two scales
-/

namespace Voronoi.Launch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}

theorem words (a : Current.Profile μ V) (t : Rate μ 0 x) :
    Rate μ 0 (fun h => TwoScales.words (V h) (x h)) :=
  ((Rate.const _).mul (a.need.add t)).add (.const 1)

theorem both (a : Current.Profile μ V) (t : Rate μ 0 x) (q : Rate μ (Current.extra μ+1) (fun h => u h h)) :
    Rate μ (Current.extra μ+1) (fun h => TwoScales.cost (V h) (x h) (u h) h) :=
  ((a.price _).density.add q).mul ((Rate.const 2).mul (Current.letters (words a t) _))

theorem wide (a : Current.Profile μ V) (t : Rate μ 1 x) :
    Rate μ 1 (fun h => TwoScales.words (V h) (x h)) :=
  ((Rate.const _).mul (a.need.rise.add t)).add (.const 1)

theorem combined (a : Current.Profile μ V) (t : Rate μ 1 x) (q : Rate μ 2 (fun h => u h h)) :
    Rate μ 2 (fun h => TwoScales.cost (V h) (x h) (u h) h) :=
  ((a.cap _).density.add q).mul ((Rate.const 2).mul ((wide a t).exp _))

theorem blocks (a : Current.Profile μ V) (d : Rate μ 1 y) (t : Rate μ 1 x) :
    Rate μ 1 (fun h => Early.length (V h) (y h) (x h)) :=
  (Rates.amount (.const 0) d (a.need.add (.const 1))).mul (Routes.strips d t)

theorem early (a : Current.Profile μ V) (q : Rate μ 2 (fun h => u h h)) :
    Rate μ 2 (fun h => Early.cost (V h) (u h) h) :=
  (a.cap _).density.add (q.mul ((Rate.const 2).mul a.need.rise.rise))

end
end Voronoi.Launch
