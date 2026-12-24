import Voronoi.Transit.Cover
import Voronoi.Annular.Rows

/-!
# Reading a single cell per contact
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

open TwoScales
variable (d : Column S a t A n b r x y z u g o o')
    (p : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η J a t B₀)
    (test : Stations.AngleTest (χ:=χ) c M π) (large : 201 ≤ R)
    (step : 20100 < ε/100000*R)
include d p test large step

theorem earlyRows (V : Motion χ) (o₀ : Branches.Traversal w)
    (plot₀ : Plot S B x y q) (sub : B ⊆ A)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D₀)
    (sz : Early.length V D₀ (size V M) ≤ n₀) :
    Guides.Test B x y (w ∘ q) n₀ (Early.cost V (cost V M π) (levels S.n)) := by
  intro I a₀ used edge₀ ord
  let v (j) (e : ↥I) : Early.Visit S f (fun _ => 0) (length S) (Used A x y)
      e.val.1 e.val.2 := by
    have d₁ := plot₀ _ (used j e)
    have h := Prod.mk.inj (edge₀ j e : (x (a₀ j e),y (a₀ j e)) = (e.val.1,e.val.2))
    unfold Markers.span at d₁
    rw [h.1,h.2] at d₁
    refine ⟨(a₀ j e).val,q (a₀ j e),q (a₀ j e),le_rfl,?_,d₁,_,sub (used j e),rfl,h⟩
    exact mul_nonneg (by norm_num) (q _).pos.le
  refine Early.count V o₀ (by linarith only [large]) pack sz ?_ I v ord
  intro F O W δ a b
  exact graph d p test large step V a.table b

end
end Voronoi.Annular
