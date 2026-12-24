import Voronoi.Guides.Pay

/-!
# Different times for different observations of the same edge
-/

namespace Voronoi.Guides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

variable {p q : ↥S.M → Node f} {T : Finset ℕ} {a₁ a₂ : ℕ} {c : ℝ} {Y : R3}

def Spaced (S : Sample R3 χ) (t : Finset S.label → ℝ)
    (B : Finset ↥S.M) (r : ↥S.M → ℤ) (x y : ↥S.M → S.label) :=
  ∀ i ∈ B, ∀ k ∈ B, Link S t x y i k → r i = r k → i = k

theorem Spaced.flip (h : Spaced S t B r x y) : Spaced S t B r y x :=
  fun i a k b e => h i a k b e.flip

theorem injective (o₀ : Branches.Traversal w) : Function.Injective w := by
  intro P Q e
  exact le_antisymm (o₀.between le_rfl e.le e.ge) (o₀.between le_rfl e.ge e.le)

variable (d : Column S a t A n b r x y z u g o o') (loc : Placed S t A s)
    (plot₀ : Plot S B x y q) (sub : B ⊆ A) (gap : Spaced S t B r x y)
    (o₀ : Branches.Traversal w)
include d loc plot₀ sub gap o₀

theorem coincidence (hi : i ∈ B) (hk : k ∈ B) (e : edge x y k = edge x y i)
    (v₀ : w (q i) = w (q k)) : i = k := by
  have g₁ := injective o₀ v₀
  have small (j) (hj : j ∈ B) : (q j).radius ≤ 10^27*t j.val := by
    have d₀ : Seen S a t j.val (x j) (y j) (power n (b j)) (s j).center (s j).radius :=
      ⟨(d.entry _ (sub hj)).toThin,loc _ (sub hj)⟩
    exact ((plot₀ _ hj).near _ (.inl rfl)).1.trans
      (d₀.span.trans (by linarith only [d₀.atCell.large]))
  have h : Link S t x y i k := by
    rcases le_total (t i.val) (t k.val) with v|v
    · exact returns plot₀ hi hk e v le_rfl g₁.le (small i hi)
    exact (returns plot₀ hk hi e.symm v le_rfl g₁.ge (small k hk)).symm
  apply gap _ hi _ hk h
  rcases lt_trichotomy (r i) (r k) with l|l|l
  · exact False.elim ((distinct d plot₀ sub hi hk h l).ne (congrArg Node.radius g₁))
  · exact l
  exact False.elim ((distinct d plot₀ sub hk hi h.symm l).ne (congrArg Node.radius g₁.symm))

end
end Voronoi.Guides
