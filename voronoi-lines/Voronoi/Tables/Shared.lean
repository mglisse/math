import Voronoi.Tables.Bill
import Voronoi.Rails.Core

/-!
# The return pattern left after paying for small radii
-/

namespace Voronoi.Tables

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {R : ↥S.M → ℝ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}

/-- Both radii are below a common maximum. For each comparison we
use the power at its first mark alone. -/
structure CloseAt (S : Sample R3 χ) (b : ↥S.M → ℕ) (x y : ↥S.M → S.label)
    (i j : ↥S.M) : Prop where
  left : x j = x i
  right : y j = y i
  radius : S.r j.val < ceiling (b i)^3*S.r i.val
  length : ShortPairs.length S j.val (x i) (y i) ≤
    2*ceiling (b i)^3*ShortPairs.length S i.val (x i) (y i)
  shift : ‖S.Q j.val (x i)-S.Q i.val (x i)‖ ≤
    3*ceiling (b i)^3*ShortPairs.length S i.val (x i) (y i)

theorem close_at (p : Side S a t A n b x y z) (r : Reading S a t A n b x y s R)
    (w : Coherent A x y s R) (hi : i ∈ A) (hj : j ∈ A)
    (e : record x y s i = record x y s j) (near : ¬ Far S b R i) :
    CloseAt S b x y i j := by
  obtain ⟨l,d,m⟩ := key.mp e.symm
  have g : S.r j.val < ceiling (b i)^3*S.r i.val :=
    (r _ hj).below.trans_lt ((w _ hi _ hj e).symm.trans_lt (lt_of_not_ge near))
  have v := r _ hj
  rw [l,d,m] at v
  have k := p.same _ hi _ hj l
  exact ⟨l,d,g,(r _ hi).near_length v.toSeen k g.le,
    (r _ hi).near_position v.toSeen k (one_le_pow₀ (one_le_ceiling _)) g.le⟩

def Returns (S : Sample R3 χ) (A : Finset ↥S.M) (b : ↥S.M → ℕ)
    (x y : ↥S.M → S.label) (m : ℕ) :=
  ∀ B ⊆ A, (∀ i ∈ B, ∀ j ∈ B, CloseAt S b x y i j) → (B.image b).card ≤ m

end
end Voronoi.Tables
