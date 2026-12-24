import Voronoi.Road.Trial
import Voronoi.Travel.Outer

/-!
# The normal test with no conversion to disjoint intervals
-/

namespace Voronoi.Road

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Breadth Travel
open Synchrony

open Tier

def rows (P : Angles χ) (n : ℕ) := 2*((P.atQ 0).b+n)+1

def cost (P : Angles χ) (n h r : ℕ) :=
  density (2^(rows P n) * (P.labels h + r))

theorem rows_cost (P : Angles χ) (l : Rate μ 1 f) :
    Rate μ 1 (fun h => rows P (f h)) :=
  ((Rate.const 2).mul ((Rate.const _).add l)).add (.const 1)

theorem cost_bound (t : Rate μ 0 P.labels) (l : Rate μ 1 f) (s : Rate μ 2 g) :
    Rate μ 2 (fun h => cost P (f h) h (g h)) :=
  (((rows_cost P l).exp 2).mul (t.rise.rise.add s)).density

def gap (P : Angles χ) :=
  let p := P.atQ 0
  max 40000 (max (32*p.K) (10000000000000000000*Width.cut p))

end
end Voronoi.Road
