import Voronoi.Annular.Return
import Voronoi.TopPins.Paths

/-!
# A length assigned only to specified occurrences of a short pair
-/

namespace Voronoi.PressureJump

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows TopRows SpatialTree
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀}
variable {F₀ : Finset ↥S.M} {p q₀ : Finset S.label → ℝ}
variable {x₀ y₀ z₀ : ↥S.M → S.label} {u₀ : ↥S.M → Node f}
variable {r₀ : ↥S.M → ℤ} {b₀ : ↥S.M → ℕ} {g : Frame R3} {o' : Bool}
variable {P₀ : Stations.Data S.label} {w : Finset S.label → S.label → S.label → ℝ}

/-- An unused pair has value zero and cannot occur in a table whose
two contacts are both close on the assigned scale. -/
def assignedLength (A : Finset ↥S.M) (x y : ↥S.M → S.label) (i : Finset S.label) (u v : S.label) :=
  if Annular.Used A x y i u v then ShortPairs.length S i u v else 0

theorem at_mark {k : ↥S.M} (a : k ∈ F₀) :
    assignedLength F₀ x₀ y₀ k.val (x₀ k) (y₀ k) = Markers.span S x₀ y₀ k := by
  exact if_pos (show Annular.Used F₀ x₀ y₀ k.val (x₀ k) (y₀ k) from ⟨k,a,rfl,rfl,rfl⟩)

theorem used {I : Finset S.label} {u v : S.label} (a : S.Hit I u v)
    {K : ℝ} (h : dist (S.Q I u) O ≤ K*assignedLength F₀ x₀ y₀ I u v)
    (l : dist (S.Q I v) O ≤ K*assignedLength F₀ x₀ y₀ I u v) : Annular.Used F₀ x₀ y₀ I u v := by
  by_contra no
  rw [assignedLength,if_neg no,mul_zero] at h l
  exact ContactOrder.different a ((dist_le_zero.mp h).trans (dist_le_zero.mp l).symm)

theorem short {I : Finset S.label} {u v : S.label}
    (c₀ : Markers.Column S p q₀ F₀ k b₀ r₀ x₀ y₀ z₀ u₀ g o o')
    (a : Annular.Used F₀ x₀ y₀ I u v) :
    assignedLength F₀ x₀ y₀ I u v = Tilted.scale S I u v ∧
    Tilted.scale S I u v = ShortPairs.length S I u v := by
  rw [assignedLength,if_pos a]
  obtain ⟨i,m,rfl,rfl,rfl⟩ := a
  rw [Tilted.scale,if_pos (c₀.entry i m).short]
  exact ⟨rfl,rfl⟩

end
end Voronoi.PressureJump
