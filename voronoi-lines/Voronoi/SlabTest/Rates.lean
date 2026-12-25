import Voronoi.SlabTest.Policy

/-!
# Cost of a table with an unknown center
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

namespace Policy

def length (P₀ : Policy χ) (D q h : ℕ) := RowPlanes.width D (P₀.need h) q

def total (P₀ : Policy χ) (B h : ℕ) := max (P₀.cost h) B

theorem lengths (P₀ : Policy χ) (a : Tier.Rate .height 0 x₀) (c : Tier.Rate .height 0 y₀) :
    Tier.Rate .height 0 (fun h => P₀.length (x₀ h) (y₀ h) h) :=
  P₀.short.mul ((((Tier.Rate.const 2).mul c).add (.const 1)).mul
    (((Tier.Rate.const 4).mul a).add (.const 1)))

theorem totals (P₀ : Policy χ) (a : Tier.Rate .height 1 g₀) :
    Tier.Rate .height 1 (fun h => P₀.total (g₀ h) h) :=
  (P₀.cheap.add a).mono fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

end Policy

end
end Voronoi.SlabTest
