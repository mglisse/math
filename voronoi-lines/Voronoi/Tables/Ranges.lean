import Voronoi.Tables.Anchor
import Voronoi.Tables.Few

/-!
# What sharing a record or following a branch implies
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

def words (n : ℕ) (s : ↥S.M → Node f) (R : ↥S.M → ℝ) :=
  Scopes.cell f.toGrid (n*12) (fun i => (s i).center) (fun i => (s i).radius) R

abbrev point (n : ℕ) (s : ↥S.M → Node f) (R : ↥S.M → ℝ) (b : ↥S.M → ℕ) :=
  Scopes.locate (words n s R) b

theorem nested (n : ℕ) (s : ↥S.M → Node f) (R : ↥S.M → ℝ) : Scopes.Nested (words n s R) :=
  Scopes.nested ..

variable (p : Side S a t A n b x y z) (r : Reading S a t A n b x y s R)
include p r

theorem localized (q : Placed S t A u) :
    Scopes.Localized A b (record x z u) (n*12) (fun i => (s i).center)
      (fun i => (s i).radius) R := by
  intro i hi j hj e d
  obtain ⟨l,_,g⟩ := key.mp e.symm
  have v := r _ hj
  have w := q _ hj
  rw [l,← d] at v
  rw [g] at w
  have a₀ := (r _ hi).fixed v (q _ hi) w (p.same _ hi _ hj l)
  simp only [ScaleLe,power,← pow_mul] at a₀
  exact ⟨a₀.1,a₀.2.1,a₀.2.2⟩

theorem from_branch (h : Bands S a A n b)
    (hi : i ∈ A) (hj : j ∈ A) (far : Far S b R i)
    (l : point n s R b i < point n s R b j) (e : x j = x i) :
    Rungs.From S a i.val j.val (x i) (y i) (y j) := by
  obtain ⟨d,w⟩ := (nested n s R).strict.mp l
  obtain ⟨a₀,b₀,_⟩ := Scopes.same_cell.mp w
  have z₀ : f.scale 0 ≤ (s i).radius := f.grow (Nat.zero_le (s i).height)
  have w₀ := Scopes.same_position (f:=f.toGrid) (i:=i) (j:=j) (ρ:=fun i => (s i).radius)
    (X:=fun i => (s i).center) z₀ (s i).inside (s j).inside w
  have up : ceiling (b i) ≤ power n (b i) :=
    le_self_pow₀ (one_le_ceiling _) (Nat.ne_of_gt h.pos)
  have local₀ : Close (power n (b i)) (s i).center (s j).center (s i).radius (s j).radius := by
    refine ⟨(Scopes.close (s j).pos a₀).trans (mul_le_mul_of_nonneg_right up (s j).pos.le),
      (Scopes.close (s i).pos a₀.symm).trans (mul_le_mul_of_nonneg_right up (s i).pos.le),?_⟩
    refine w₀.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
      (s i).pos.le) (by norm_num))
    rw [power,← pow_mul]
    exact pow_le_pow_right₀ (one_le_ceiling _) (by have := h.pos; omega)
  have v := r _ hj
  rw [e] at v
  exact (r _ hi).start v local₀ (p.same _ hi _ hj e) (h.high _ hi)
    (Scopes.close (r _ hj).positive b₀) far (h.gap _ hj _ hi d) up

end
end Voronoi.Tables
