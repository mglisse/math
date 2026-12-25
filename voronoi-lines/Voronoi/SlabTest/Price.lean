import Voronoi.SlabTest.Rates

/-!
# Use one of the two prices without partitioning the graph
-/

namespace Voronoi.SlabTest

open Finset SpatialTree Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Copies TwoScales Early RowPlanes Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y u v z : S.label}
variable {O : R3} {L R a b : ℝ} {D n q k m h B : ℕ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {P Q : Node f} {w : Node f → ℕ}
variable {F G : S.label → S.label → Prop} {V : Motion χ}
variable {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
variable {good : Finset S.label → S.label → S.label → Prop}

variable {r : Rows S f U l good F n} {s : Rows S f U l good G m}

variable {p : Early.Visit S f U l good x y}
variable {d b₀ : ℕ}
variable {P₀ : Policy χ} {x₀ y₀ g₀ : ℕ → ℕ}

theorem price (P₀ : Policy χ) (o : Branches.Traversal w) (u : Ordered w r) (pr : 1 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D)
    (sz : P₀.length D q (levels S.n) ≤ n)
    (test : Early.Test S U l good R q B) :
    Price id (fun x _ => x) F (P₀.total B (levels S.n)) := by
  rcases either o u pr pack sz test with p|p
  · exact (P₀.move p).grow (le_max_left ..)
  exact p.grow (le_max_right ..)

end
end Voronoi.SlabTest
