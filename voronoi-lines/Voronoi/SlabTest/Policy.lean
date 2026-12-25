import Voronoi.ParallelPlanes.Cover
import Voronoi.Crown.Length

/-!
# The size and price of the parallel plane test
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

structure Policy (χ : Option ℕ) where
  need : ℕ → ℕ
  cost : ℕ → ℕ
  short : Tier.Rate .height 0 need
  cheap : Tier.Rate .height 1 cost
  move : ∀ {S : Sample R3 χ} {F : S.label → S.label → Prop},
    Planes S F (need (levels S.n)) → Price id (fun x _ => x) F (cost (levels S.n))

open Exposure.Flow.StraightSlice

def need (d k h : ℕ) := horizontal d k (Current.rounds h)

def fee (d k h : ℕ) :=
  density (ParallelPlanes.fee d k (Current.rounds h) (need d k h))

theorem fee_rate (d k : ℕ) : Tier.Rate .height 1 (fee d k) :=
  ((Tier.Rate.const 16).mul (MonotoneSlice.parallel d k (MonotoneSlice.steps d k))).density

def policy (χ : Option ℕ) : Policy χ := by
  let k := LinearSlice.finite_paths.choose
  refine ⟨need (χ.getD 0) k,fee (χ.getD 0) k,MonotoneSlice.steps _ _,fee_rate _ _,?_⟩
  intro S F p
  apply Price.sparse _ S.rank_size
  exact ParallelPlanes.cover LinearSlice.finite_paths.choose_spec
    (MonotoneSlice.tower_cap _) le_rfl p

end
end Voronoi.SlabTest
