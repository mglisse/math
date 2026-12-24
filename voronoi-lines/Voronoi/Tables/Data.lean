import Voronoi.Rails.Across
import Voronoi.Rails.Long

/-!
# A table of indices, short partners and cells
-/

namespace Voronoi.Tables

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {R : ↥S.M → ℝ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}

def power (n m : ℕ) := ceiling m ^ n

structure Bands (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (A : Finset ↥S.M) (n : ℕ) (b : ↥S.M → ℕ) : Prop where
  pos : 1 ≤ n
  high : ∀ i ∈ A, 10^8 ≤ ceiling (b i)
  low : ∀ i ∈ A, ceiling (b i)*a i.val ≤ 1
  gap : ∀ i ∈ A, ∀ j ∈ A, b i < b j → power n (b i)^4 ≤ ceiling (b j)

/-- Each orientation of the short chord is used once, to control
the long pair at its first endpoint. -/
structure Side (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (A : Finset ↥S.M) (n : ℕ) (b : ↥S.M → ℕ)
    (x y z : ↥S.M → S.label) : Prop where
  both : ∀ i ∈ A, Both S a t i.val (x i) (y i) (z i) (power n (b i))
  same : ∀ i ∈ A, ∀ j ∈ A, x j = x i → Same S a i.val j.val (x i)
  cap : ∀ i ∈ A, ∀ j ∈ A, x j = x i → ShortPairs.angle S i.val j.val (x i) ≤ 1

def Placed (S : Sample R3 χ) (t : Finset S.label → ℝ)
    (A : Finset ↥S.M) (s : ↥S.M → Node f) :=
  ∀ i ∈ A, Tilted.Located S t (s i).center (s i).radius i.val

def record (x y : ↥S.M → S.label) (s : ↥S.M → Node f) (i : ↥S.M) :=
  ((x i,y i),s i)

theorem key : record x y s i = record x y s j ↔
    x i = x j ∧ y i = y j ∧ s i = s j := by simp [record,and_assoc]

def Reading (S : Sample R3 χ) (a t : Finset S.label → ℝ) (A : Finset ↥S.M)
    (n : ℕ) (b : ↥S.M → ℕ) (x y : ↥S.M → S.label)
    (s : ↥S.M → Node f) (R : ↥S.M → ℝ) :=
  ∀ i ∈ A, Address S a t i.val (x i) (y i) (power n (b i)) (s i).center (s i).radius (R i)

theorem Reading.rev (w : Reading S a t A n b x y s R) : Reading S a t A n b y x s R :=
  fun i a => (w i a).rev

def Far (S : Sample R3 χ) (b : ↥S.M → ℕ) (R : ↥S.M → ℝ) (i : ↥S.M) :=
  ceiling (b i)^3*S.r i.val ≤ R i

theorem Bands.sub (p : Bands S a A n b) (h : B ⊆ A) : Bands S a B n b :=
  ⟨p.pos,fun _ e => p.high _ (h e),fun _ e => p.low _ (h e),fun _ e _ g => p.gap _ (h e) _ (h g)⟩

theorem Side.sub (p : Side S a t A n b x y z) (h : B ⊆ A) : Side S a t B n b x y z :=
  ⟨fun _ e => p.both _ (h e),fun _ e _ g => p.same _ (h e) _ (h g),
    fun _ e _ g => p.cap _ (h e) _ (h g)⟩

end
end Voronoi.Tables
