import Voronoi.Annular.Blocks

/-!
# A graph bound from separated annuli at the short length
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

def size (V : Motion χ) (M : ℕ) := words V (2*Powers.rows V M)
def cost (V : Motion χ) (M : ℕ) (π : ℕ → ℕ) := TwoScales.cost V (2*Powers.rows V M) (Powers.cost V M π)

theorem slow (V : Motion χ) (M : ℕ) (p : Slow π) : Slow (cost V M π) :=
  TwoScales.slow_cost V _ (Powers.slow V M p)

variable (d : Column S a t A n b r x y z u g o o')
    (p : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η J a t B₀)
    (test : Stations.AngleTest (χ:=χ) c M π) (large : 201 ≤ R)
    (step : 20100 < ε/100000*R)
include d p test large step

theorem graph (V : Motion χ) {W₀ : Chords.Table S (size V M)}
    {δ : Annuli (size V M) (ratio 32 R)}
    (table : Table S O F (length S) W₀ 32 R δ) (used : ListedRows A x y F W₀) :
    Price id (fun x _ => x) F (cost V M π (levels S.n)) := by
  refine Price.steps (m:=V.need+2*Powers.rows V M) (tag S O (length S) W₀)
    (Nat.lt_succ_self _) (fun x y _ r => cover S O (length S) W₀ r x y) ?_
  intro key f
  let W := fun x y => F x y ∧ ∀ t, tag S O (length S) W₀ key (f t) x y
  have b : ∀ ⦃x y⦄, W x y → F x y := fun _ _ h => h.1
  cases key with
  | none =>
    exact (table.move V (by omega) f b (fun _ _ h => h.2)).grow (Nat.le_add_right _ _)
  | some e =>
    have pin := table.pin (e:=e) f b (fun _ _ h => h.2)
    have sub : ListedRows A x y W (Chords.pass W₀ f) := fun _ _ h r => used (b h) (f r)
    obtain ⟨a₀,b₀⟩ := enough d p sub pin large (m:=Powers.rows V M) (by omega)
    exact (Powers.blocks V p test large step le_rfl a₀ b₀).grow (Nat.le_add_left _ _)

end
end Voronoi.Annular
