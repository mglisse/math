import Voronoi.Guides.Point

/-!
# Putting each observation on the tree at the length of its short chord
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

def Plot (S : Sample R3 χ) (A : Finset ↥S.M) (x y : ↥S.M → S.label)
    (q : ↥S.M → Node f) :=
  ∀ i ∈ A, TwoScales.Entry S i.val (x i) (y i) 32 (Markers.span S x y i) (q i)

theorem Plot.sub (d : Plot S A x y q) (l : B ⊆ A) : Plot S B x y q :=
  fun _ h => d _ (l h)

theorem Plot.flip (d : Plot S A x y q) : Plot S A y x q := by
  intro i hi
  refine ⟨(d _ hi).hit.symm,le_rfl,?_⟩
  unfold Markers.span
  rw [length_comm]
  exact fun z l => (d _ hi).near _ l.symm

theorem plot (w₀ : ∀ i, Tilted.Track S t i.val (p i) (q i))
    (d : ∀ i, S.Hit i.val (x i) (y i) ∧ Powers.ShortAt S i.val (x i) (y i)) :
    ∃ s : ↥S.M → Node f, Plot S univ x y s := by
  have one (i) := (w₀ i).scan.see (d i).1
  choose s _ _ a₀ using one
  refine ⟨s,fun i _ => ?_⟩
  have e := a₀ i
  rw [Tilted.scale,if_pos (d i).2] at e
  exact e

def localGuide (S : Sample R3 χ) (w : Node f → ℕ) (T : Finset ℕ)
    (x y : ↥S.M → S.label) (j : ↥S.M) :=
  times w T (S.Q j.val (x j)) (Markers.span S x y j)

theorem aimed (d : Plot S A x y q) (hi : i ∈ A) (hk : k ∈ A)
    (l : Link S t x y i k) (v : Witness S x y i j k)
    (order : 16*Markers.span S x y i ≤ Markers.span S x y k)
    (o₀ : Branches.Traversal w) (a₀ : w (q i) ∈ T) :
    divides (localGuide S w T x y j) (w (q i)) (w (q k)) := by
  have c₀ := (d _ hi).near _ (.inl rfl)
  have c₁ := (d _ hk).near _ (.inl rfl)
  unfold localGuide Markers.span
  unfold Markers.span at c₀ c₁ order
  rw [l.left,l.right] at c₁ order
  rw [v.1]
  refine lifted o₀ a₀ c₀ v.2.low ?_ ?_ ?_
  · linarith only [v.2.high,c₁.2.1,(q k).pos]
  · linarith only [c₀.1,c₁.2.1,order]
  rw [dist_eq_norm]
  exact v.2.near

end
end Voronoi.Guides
