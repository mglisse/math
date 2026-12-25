import Voronoi.GuideRows.Estimate

/-!
# Adding the accounts by index and by radius band
-/

namespace Voronoi.GuideRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers Guides Breadth Paths Copies Tier
open scoped Classical
noncomputable section

variable {d : ℕ}
variable {S : Sample R3 (some d)} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

variable {q : ↥S.M → Node f} {o₁ o₂ : Bool} {K₀ D₀ D₁ n₀ J M : ℕ}
variable {c ε η R H G δ : ℝ} {B₀ : Stations.Data S.label}

theorem count (d₂ : Column S a t A n b r x y z u g o o')
    (d₀ : Column S a t A n b r y x z v g o₁ o₂)
    (loc : Placed S t A s) (short : Listed A U x y s) (left : Listed A U x z u)
    (right : Listed A U y z v) (single : UnitCost A b x y z K) (band : UnitCost A r x y z K₀)
    (plot₀ : Plot S A x y q) (pack : Spatial.Packing (R3 × ℝ) 1600 D)
    (pr : 2 ≤ R)
    (pk₀ : Spatial.Packing (R3 × ℝ) (64*(8*1+2)^4) D₀)
    (pk₁ : Spatial.Packing (R3 × ℝ) (64*(8*(1*(16*R))+2)^4) m)
    (tree : Spatial.Packing (R3 × ℝ) 32 D₁)
    (test : TopRows.Test S (fun _ => 0) (PressureJump.assignedLength A x y)
      32 R (levels S.n) (D₀*2) n₀ J) :
    A.card ≤ U.card*Markers.amount K K₀ (total D D₀ m (TopPicks.length D₁ (n₀+1)) (levels S.n) J) := by
  obtain ⟨w,_,v₀⟩ := Node.walks f
  apply Markers.count d₂ d₀ left right single band
  intro B sub gap a₁ a₂
  exact estimate d₂ d₀ loc short (plot₀.sub sub) sub gap v₀.left pack a₁ a₂
    pr pk₀ pk₁ tree test

end
end Voronoi.GuideRows
