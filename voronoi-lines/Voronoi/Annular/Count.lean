import Voronoi.Annular.Rows

/-!
# Counting a family that uses a prescribed list of pair records
-/

namespace Voronoi.Annular

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers Guides Breadth Paths Copies
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}
variable {c ε η R J : ℝ} {M q₀ l₀ n₀ D₀ : ℕ} {e : Bool} {π : ℕ → ℕ}
variable {F G : S.label → S.label → Prop} {W₀ : Chords.Table S n₀}
variable {B₀ : Stations.Data S.label} {I : Finset (S.label × S.label)}
variable {q : ↥S.M → Node f} {U₀ : Finset S.label} {P₀ : Angles χ}

variable {o₁ o₂ : Bool} {K₀ : ℕ}

theorem count (V : Motion χ) (d : Column S a t A n b r x y z u g o o')
    (d₀ : Column S a t A n b r y x z v g o₁ o₂)
    (loc : Placed S t A s) (short : Listed A U x y s) (left : Listed A U x z u)
    (right : Listed A U y z v) (single : UnitCost A b x y z K) (band : UnitCost A r x y z K₀)
    (p : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η J a t B₀)
    (test : Stations.AngleTest (χ:=χ) c M π) (large : 201 ≤ R)
    (step : 20100 < ε/100000*R) (plot₀ : Plot S A x y q)
    (pack : Spatial.Packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2) D₀)
    (free : Spatial.Packing (R3 × ℝ) 1600 D)
    (sz : Anchors.amount 0 D₀ (size V M+1) ≤ n₀) :
    A.card ≤ U.card*Markers.amount K K₀ (total D n₀ (levels S.n) (cost V M π (levels S.n))) := by
  obtain ⟨w,_,v₀⟩ := Node.walks f
  apply Markers.count d d₀ left right single band
  intro B sub gap a₁ a₂
  exact Guides.estimate d d₀ loc short (plot₀.sub sub) sub gap v₀.left free a₁ a₂
    (rows d p test large step V v₀.left (plot₀.sub sub) sub pack sz)

def price (D n₀ h K K₀ L : ℕ) :=
  Markers.amount K K₀ (total D n₀ h L)*2 + 1

theorem small_at {f₁ f₂ : ℕ → ℕ} {j₀ : ℕ} (a : Agreement.Bound j₀ f₁)
    (b : Agreement.Bound j₀ f₂) (c : Agreement.Bound j₀ π) (D n₀ : ℕ) :
    Agreement.Bound j₀ (fun h => price D n₀ h (f₁ h) (f₂ h) (π h) + 1) := by
  have v : Agreement.Bound j₀ (fun h => total D n₀ h (π h)) :=
    (Recursive.price j₀ n₀).mul ((Agreement.Bound.const 1).add (c.mul (.const _)))
  exact ((((a.add b).mul (v.add (.const (2*Markers.fee)))).mul
    (.const 2)).add (.const 1)).add (.const 1)

theorem small {f₁ f₂ : ℕ → ℕ} (a : Repetition.Small f₁) (b : Repetition.Small f₂)
    (c : Slow π) (D n₀ : ℕ) :
    Repetition.Small (fun h => price D n₀ h (f₁ h) (f₂ h) (π h) + 1) :=
  ((((a.add b).mul ((Repetition.Small.costs (Guides.slow c D n₀)).add
    (.const (2*Markers.fee)))).mul (.const 2)).add (.const 1)).add (.const 1)

end
end Voronoi.Annular
