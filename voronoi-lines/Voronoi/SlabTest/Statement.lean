import Voronoi.SlabTest.Bound

/-!
# Polynomial length when the center is unknown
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

open Towers

theorem ordered_rows (χ : Option ℕ) :
    ∃ C : ℕ, ∀ {S : Sample R3 χ} {X : Finset R3} {f : SpatialTree.Levels X}
      {w : Node f → ℕ} {R : ℝ} {D n q B : ℕ}
      {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
      {good : Finset S.label → S.label → S.label → Prop},
    Branches.Traversal w → 1 ≤ R →
    Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D →
    (logStar S.n+2)^C * ((2*q+1)*(4*D+1)) ≤ n →
    Early.Test S U l good R q B →
    ∀ (I : Finset (S.label × S.label))
      (r : Fin n → ∀ e : I, Visit S f U l good e.val.1 e.val.2),
    (∀ i j, i < j → ∀ e p, w (r i e).base < w (r j p).top) →
    Timeline.Cheap I (max (2^((logStar S.n+2)^C)) B) := by
  obtain ⟨C,h⟩ := (policy χ).large
  refine ⟨C,?_⟩
  intro S X f w R D n q B U l good o pr pack sz test I r u p
  have v := h S.n D q B
  exact (count (policy χ) o pr pack (v.1.trans sz) test I r u p).trans
    (Nat.mul_le_mul_right _ v.2)

end
end Voronoi.SlabTest
