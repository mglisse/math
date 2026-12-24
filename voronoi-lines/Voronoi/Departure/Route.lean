import Voronoi.Departure.Often

/-!
# Copies of one line as different vertices
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

/-- The order on the copies of a label resolves equal directions. Each
neighbor has a different label. If i has a long edge, earlier copies on its
own line must be far from i. -/
structure Route (V : Finset ι) (Z : ι → R3) where
  Label : Type
  label : ι → Label
  rank : ι → ℕ
  join : ι → ι → Prop
  flip : ∀ ⦃i j⦄, join i j → join j i
  diff : ∀ ⦃i j⦄, join i j → label i ≠ label j
  target : ∀ ⦃i j k⦄, join i j → join i k → j ≠ k → label j ≠ label k
  far : ∀ ⦃i j⦄, join i j → ∀ ⦃c⦄, c ∈ V → label c = label i → rank c ≤ rank i →
    dist (Z c) (Z i) ≤ dist (Z i) (Z j)/100 → c = i

namespace Route

def single (V : Finset ι) (Z : ι → R3) : Route V Z where
  Label := ι
  label := id
  rank := fun _ => 0
  join := Ne
  flip _ _ := Ne.symm
  diff _ _ := id
  target _ _ _ _ _ := id
  far _ _ _ _ _ e _ _ := e

variable (R : Route V Z) {W : Finset ι}

def sub (s : W ⊆ V) : Route W Z where
  Label := R.Label
  label := R.label
  rank := R.rank
  join := R.join
  flip := R.flip
  diff := R.diff
  target := R.target
  far _ _ h _ m := R.far h (s m)

/-- Other copies of the winning lines must be excluded from strict comparisons. -/
def others (a b : ι) := V.filter fun x => R.label x ≠ R.label a ∧ R.label x ≠ R.label b

theorem flip_others (a b : ι) : R.others b a = R.others a b := by
  ext i
  simp only [others,mem_filter]
  exact and_congr_right' and_comm

theorem sub_others (a b : ι) : R.others a b ⊆ V := filter_subset _ _

end Route

end
end Voronoi.Departure
