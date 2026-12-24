import Voronoi.Annular.Return

/-!
# Every other row has enough room for the previous pressures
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

def even (h : 2*m ≤ n₀) (i : Fin m) : Fin n₀ := ⟨2*i.val,by omega⟩
def odd (h : 2*m ≤ n₀) (i : Fin m) : Fin n₀ := ⟨2*i.val+1,by omega⟩

theorem first (h : 2*m ≤ n₀) (i : Fin m) : even h i < odd h i := Nat.lt_succ_self _

theorem second (h : 2*m ≤ n₀) {i j : Fin m} (lt : i < j) : odd h i < even h j := by
  change 2*i.val+1 < 2*j.val
  omega

open TwoScales
variable (d : Column S a t A n b r x y z u g o o')
    (p : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η J a t B₀)
    (used : ListedRows A x y F W₀) (pin : Pinned S O F (length S) W₀ R e)
    (large : 201 ≤ R)
include d p used pin large

theorem growth (h : 2*m ≤ n₀) {i j : Fin m} (lt : i < j)
    {x₀ y₀ u₀ v₀ : S.label} (a₀ : F x₀ y₀) (b₁ : F u₀ v₀) :
    R * Tilted.start t (W₀ (even h i) x₀ y₀) ≤
      length S (W₀ (even h j) u₀ v₀) u₀ v₀ := by
  have z₀ := (mul_le_mul_of_nonneg_right large (length_pos (pin.hit a₀ (even h i))).le).trans
    (pin.grow a₀ a₀ (first h i))
  have g₁ := pressure d p.measured (used a₀ (even h i)) (used a₀ (odd h i)) z₀
    (pin.near a₀ _) (pin.near a₀ _) (pin.small a₀ _)
  exact (mul_le_mul_of_nonneg_left g₁ (by linarith only [large] : 0 ≤ R)).trans
    (pin.grow a₀ b₁ (second h lt))

theorem enough (h : 2*m ≤ n₀) :
    Pinned S O F (fun i _ _ => S.d i) (Chords.pass W₀ (even h)) R e ∧
    Powers.Spaced S (Tilted.start t) (Tilted.scale S) F (Chords.pass W₀ (even h)) := by
  have small {x y : S.label} (l : F x y) (i) :
      length S (W₀ i x y) x y ≤ S.d (W₀ i x y) :=
    Aspect.span (pin.hit l i).mem (pin.hit l i).left (pin.hit l i).right
  have big (i) (hi : i ∈ S.M) : S.d i ≤ Tilted.start t i := by
    unfold Tilted.start
    linarith only [diameter_le p.measured hi,p.measured.pt _ hi]
  refine ⟨⟨fun _ _ l i => pin.hit l (even h i),
    fun _ _ l i => le_trans (pin.small l (even h i)) (small l _),
    fun _ _ l i z w => (pin.near l (even h i) z w).trans
      (mul_le_mul_of_nonneg_left (small l _) zero_le_two),?_⟩,?_⟩
  · intro x y u v l g i j lt
    exact (mul_le_mul_of_nonneg_left (big _ (pin.hit l (even h i)).mem)
      (by linarith only [large] : 0 ≤ R)).trans
      ((growth d p used pin large h lt l g).trans (small g _))
  intro i j lt x y u v l g
  have b := big _ (pin.hit l (even h i)).mem
  have c := (S.positive_d _ (pin.hit l (even h i)).mem).le.trans b
  have s₀ := (le_mul_of_one_le_left c (show 1 ≤ R by linarith only [large])).trans
    (growth d p used pin large h lt l g)
  unfold Tilted.scale
  split
  · exact s₀
  exact s₀.trans (small g _)

end
end Voronoi.Annular
