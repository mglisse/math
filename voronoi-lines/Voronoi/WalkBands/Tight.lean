import Voronoi.ListCopies.Lists
import Voronoi.SixEdges.Bound
import Voronoi.ThinCodes.Caps

/-!
# Small connected sets and their common contact data
-/

namespace Voronoi.WalkBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies SmallStars
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {B : Scale R3} {j₀ : ℕ} {u₀ : ℝ} {M : Finset (Edge S)}

/-- Variation of both feet and both normals. -/
def Tight (T : Table S Z n) (E : Finset Z) (c : ℝ) :=
  ∀ x ∈ E, ∀ y ∈ E, dist (ListCopies.details T x) (ListCopies.details T y) ≤ c

def Vertical (T : Table S Z n) (E : Finset Z) (B : Scale R3) :=
  ThinCodes.band E T.D B.D ∧ ∀ x ∈ E, ∀ a, ‖T.N x a-B.N‖ ≤ 9*B.D

def Along (T : Table S Z n) (E : Finset Z) (B : Scale R3) (δ : ℝ) :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ i j, ‖ListCopies.dir T B x i-ListCopies.dir T B y j‖ ≤ δ

theorem small_pair (t : V a x = V a y) : Small V {x,y} := by
  let W : Finset Z := {x,y}
  have m : x ∈ W := by simp [W]
  have travel (w) (i : w ∈ W) : Walk V W x 2 w := by
    simp only [W,mem_insert,mem_singleton] at i
    rcases i with rfl|rfl
    · exact (Walk.start m).long (by decide)
    exact (Walk.next (.start m) t (show w ∈ W by simp [W])).long (by decide)
  refine ⟨⟨_,m⟩,(card_insert_le ..).trans (by simp),?_⟩
  exact fun _ h _ g => (travel _ h).flip.join (travel _ g)

theorem sub_pair (m : x ∈ E) (g : y ∈ E) : ({x,y} : Finset Z) ⊆ E :=
  insert_subset m (singleton_subset_iff.mpr g)

end
end Voronoi.WalkBands
