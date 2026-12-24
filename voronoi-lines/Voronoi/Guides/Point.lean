import Voronoi.Guides.Times

/-!
# All times supplied by a guide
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

variable {T : Finset ℕ} {a₁ a₂ : ℕ} {c : ℝ} {Y : R3}

def times (w : Node f → ℕ) (T : Finset ℕ) (O : R3) (L : ℝ) :=
  (cells f O L).biUnion (stops w T)

theorem covered (u : P ∈ cells f O L) : stops w T P ⊆ times w T O L :=
  fun _ m => mem_biUnion.mpr ⟨_,u,m⟩

theorem subset (w : Node f → ℕ) (T : Finset ℕ) (O : R3) (L : ℝ) :
    times w T O L ⊆ T := by
  intro t h
  obtain ⟨Z,_,e⟩ := mem_biUnion.mp h
  exact inside e

theorem bound (pack : Spatial.Packing (R3 × ℝ) 1600 D) (w : Node f → ℕ)
    (T : Finset ℕ) (O : R3) (L : ℝ) : (times w T O L).card ≤ D*4 := by
  refine card_biUnion_le.trans ?_
  have z := sum_le_sum (s:=cells f O L) (fun Z _ => Guides.two w T Z)
  rw [sum_const,smul_eq_mul] at z
  exact z.trans ((Nat.mul_le_mul_right _ (number pack f O L)).trans_eq (by ring))

theorem lifted (p : Branches.Traversal w) (a : w P ∈ T)
    (l : P.Near 32 c Y) (r₁ : c ≤ L) (e : L ≤ 100*Q.radius)
    (u : P.radius ≤ Q.radius) (d : dist O Y ≤ 2*L) :
    divides (times w T O L) (w P) (w Q) := by
  have v : P.height ≤ Q.height := f.strict.le_iff_le.mp u
  obtain ⟨Z,g,h,m⟩ := selected (l.1.trans r₁) v e
    (by linarith only [l.2.2,r₁,d,dist_triangle P.center Y O,dist_comm P.center Y,dist_comm O Y] :
      dist P.center O ≤ 5*L)
  refine (cut p a h ?_).sub (covered g)
  intro x
  exact Node.ancestors x le_rfl (le_antisymm m (Node.higher x))

end
end Voronoi.Guides
