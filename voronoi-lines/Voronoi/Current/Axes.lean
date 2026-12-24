import Voronoi.Current.Sheets
import Voronoi.Interleave.Motion

/-!
# All directions and all signs
-/

namespace Voronoi.Current

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {d n m k h J b : ℕ} {f g x : ℕ → ℕ} {χ : Option ℕ}

open Exposure.Flow.Iterated

theorem stages (μ : Basis) (d n m : ℕ) :
    Rate μ 0 (fun h => required (method μ) d n m (rounds h)) :=
  ((Rate.const _).mul (both μ d n m)).add (.const 1)

theorem axes (μ : Basis) (d n m k : ℕ) :
    Rate μ (extra μ+1) (fun h => bill (method μ) d n m k (rounds h) h) :=
  (Rate.const _).mul ((parallel d n (both μ d n m)).add (opposite μ d m))

theorem total (d n m k : ℕ) (p : Rate μ 0 f) :
    Rate μ (extra μ+1) (fun h => budget (method μ) d n m k (rounds h) (f h) h) :=
  (Rate.const 16).mul ((letters p _).mul (axes μ d n m k))

end
end Voronoi.Current
