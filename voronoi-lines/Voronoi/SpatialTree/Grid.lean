import Voronoi.SpatialTree.Parents

/-!
# Descendant intervals and spatial ranks
-/

namespace Voronoi.SpatialTree

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors
open scoped Classical
noncomputable section

variable {E ι α β γ δ : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {K a b R : ℝ} {D B h n m t u j k r : ℕ}

namespace Node

variable {f : Levels S} {A B C : Node f}

theorem up_near (t : ℕ) (A : Node f) : dist (up t A) A ≤ 2*f.scale t := by
  rcases le_total (min t f.top) A.height with h|h
  · rw [up_self h,dist_self]
    exact mul_nonneg (by norm_num) (f.pos _).le
  have v := near (up_le t A)
  rw [radius,up_at h] at v
  exact v.trans (mul_le_mul_of_nonneg_left (f.grow (min_le_left _ _)) (by norm_num))

theorem up_apart (h : up t A ≠ up t B) : f.scale t ≤ dist (up t A) (up t B) := by
  have l := le_of_not_ge (fun e => h (up_top e A B))
  exact apart (by rw [up_height,min_eq_left l]; exact le_max_right _ _)
    (by rw [up_height,min_eq_left l]; exact le_max_right _ _) h

def grid (f : Levels S) : Grid (univ : Finset (Node f)) :=
  ⟨f.scale,f.pos,f.step,up,fun _ => up_self (by simp),fun _ _ _ => mem_univ _,
    fun t A _ => up_near t A,fun _ _ _ _ _ => up_apart,fun _ _ _ => up_next⟩

theorem coarse (e : up t A = up t B) (d : A ≠ B) : (up t A).height = min t f.top := by
  apply up_at
  by_contra! h
  have k : min t f.top < B.height := by
    have q := congrArg height e
    simp only [up_height] at q
    omega
  exact d ((up_self h.le).symm.trans (e.trans (up_self k.le)))

theorem ranks {w : Node f → ℕ} (p : Branches.Traversal w) : Ranks (grid f) 0 w := by
  constructor
  · intro A _ B _
    change w A = w B ↔ up 0 A = up 0 B
    rw [up_self (by simp),up_self (by simp)]
    exact ⟨fun h => le_antisymm (p.between le_rfl h.le h.ge) (p.between le_rfl h.ge h.le),
      fun e => congrArg w e⟩
  intro t _ A _ B _ C _ l r
  change up t A = up t C → up t A = up t B
  intro h
  have z : up t A ≤ B := p.between (h.symm ▸ up_le t C)
    ((p.mono (up_le t A)).trans l) r
  by_cases same : A = C
  · subst C
    have e : A = B := le_antisymm (p.between le_rfl l r) (p.between le_rfl r l)
    rw [e]
  have v := coarse h same
  exact (up_eq.mpr ⟨z,v.trans (max_eq_right ((higher z).trans_eq v)).symm⟩).symm

theorem interval {w : Node f → ℕ} (p : Ranks (grid f) 0 w)
    (l : A ≤ B) (r : A ≤ C) {X : Node f} (b : w B ≤ w X) (c : w X ≤ w C) : A ≤ X := by
  have u : up A.height B = up A.height X :=
    p.between A.height (Nat.zero_le _) B (mem_univ _) X (mem_univ _) C (mem_univ _)
      b c ((up_above l).trans (up_above r).symm)
  exact (up_eq.mp (u.symm.trans (up_above l))).1

end Node

end
end Voronoi.SpatialTree
