import Voronoi.AngularRows.Graph
import Voronoi.OpposedRows.Count
import Voronoi.LocalKeys.Tests
import Voronoi.Travel.Scene

/-!
# Local distance tests on an augmented normal position
-/

namespace Voronoi.TurnKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

/-- The properties of the position used on each contact box.
The pressure bound H supplies the predicted directions of travel. -/
structure Data (S : Sample R3 (some d)) (U : R3) (D H M c : ℝ)
    (p : Finset S.label → R3) : Prop where
  high : OpposedRows.High S U D
  strides : Strides S H
  cost : 1000000*M*D ≤ H
  common : Breadth.Common S c
  near : ∀ i ∈ S.M, ∀ x ∈ i, dist (normal S i x) (p i) ≤ 3*scale S D i
  ratio : ∀ i ∈ S.M, ∀ j ∈ S.M, 0 < dist (p i) (p j) →
    scale S D i ≤ 4000*dist (p i) (p j)

/-- Only the angular input is used for turns large on the scale of the box. -/
structure Input (S : Sample R3 (some d)) (D c : ℝ) (p : Finset S.label → R3) : Prop where
  pos : 0 < D
  large : ∀ i ∈ S.M, 100000 * D ≤ S.r i
  box : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*D
  common : Breadth.Common S c
  near : ∀ i ∈ S.M, ∀ x ∈ i, dist (normal S i x) (p i) ≤ 3*scale S D i
  ratio : ∀ i ∈ S.M, ∀ j ∈ S.M, 0 < dist (p i) (p j) →
    scale S D i ≤ 4000*dist (p i) (p j)

theorem Data.input (v : Data S U D H M c p) : Input S D c p :=
  ⟨v.high.pos,v.high.large,v.high.box,v.common,v.near,v.ratio⟩

/-- M separates the two geometric cases. K is the scale ratio
in the graph test. -/
structure Sizes (M c K : ℝ) : Prop where
  pos : 0 < c
  tiny : c ≤ 1
  big : 10000 ≤ c*M
  wide : 100000000000000000000*M ≤ K

def table (S : Sample R3 (some d)) (T : Rows S.label Z n) : CoreTable.Table S Z n :=
  ⟨T.l,T.C,T.X⟩

theorem seen (r : Marked S.M T V E L) : PlaneCopies.Seen (table S T) V E L :=
  ⟨r.copies,fun _ l => Sample.hit (r.core _ l),fun _ l i => Sample.hit (r.step _ l i)⟩

def Wide (S : Sample R3 (some d)) (D M : ℝ) (p : Finset S.label → R3) (T : Rows S.label Z n)
    (e : Z) (i : Fin n) := M * scale S D (T.X i e) ≤ T.rad p e i

end
end Voronoi.TurnKeys
