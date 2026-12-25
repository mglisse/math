import Voronoi.EqualBoxes.Loans

/-!
# A local test inside each position
-/

namespace Voronoi.EqualBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {K G D A c M H R : ℝ}
variable {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ}
variable {B η ε C : ℝ}
variable {D₀ : DiameterRows.Scheme d} {F₀ : Finset (Finset S.label)}

def length (D₀ : DiameterRows.Scheme d) := DiameterRows.length D₀ + 2

def gap (D₀ : DiameterRows.Scheme d) (G : ℝ) := max (max D₀.K 2) G

theorem gap_large (D₀ : DiameterRows.Scheme d) (G : ℝ) : 1 < gap D₀ G :=
  lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_trans (le_max_right ..) (le_max_left ..))

theorem inside (key : Keys S w η B p) (v : Tall D₀ S) (law : Protected S w η)
    (I : Finset S.label) (h L : ℕ) (G : ℝ) :
    Realizes (Overlay.fiber S.M p I) (Guard.band S) (ℝ × R3) h L (length D₀)
      (DiameterRows.cost D₀ L) (gap D₀ G) := by
  apply LocalBits.partition (fun i => S.d i = w i) (gap_large D₀ G) (DiameterRows.pos D₀)
  intro F sub u a
  letI : DecidableEq (R3 × ℝ) := fun _ _ => Classical.propDecidable _
  have b : F ⊆ S.M := sub.trans (filter_subset _ _)
  have f (i) (m : i ∈ F) : p i = p I := (mem_filter.mp (sub m)).2
  have g : D₀.K ≤ gap D₀ G := le_trans (le_max_left ..) (le_max_left ..)
  apply LocalBits.widen _ g
  rcases a with x|x
  · exact actual key v b u f x h L
  exact assigned key law D₀ b f x h L

end
end Voronoi.EqualBoxes
