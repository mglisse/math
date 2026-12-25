import Voronoi.NodeRings.Select

/-!
# The first observation pays for the whole core
-/

namespace Voronoi.NodeRings

open Finset Exponent.Count Endpoint LocalGrid SpatialTree
open scoped Classical
noncomputable section

variable {Z α β ι U : Type} [MetricSpace U] {V : Bool → Z → β} {e z : Z}
variable {K C : ℝ} {a : Bool} {n L : ℕ} {i j : Fin n} {u : ι → U}
variable {f : Z → Name α ι} {A : α × α → Finset ι} {R : Z → Annuli n (16*K)}
variable {O : Z → U} {X : Fin n → Z → U}

variable {M : Finset U} {p : Levels M}
variable {O₀ : Z → Node p} {X₀ : Fin (n+1) → Z → Node p}
variable {r : Fin n → Z → ℝ} {w : ℝ} {x : U}

def rad (O₀ : Z → Node p) (X₀ : Fin (n+1) → Z → Node p) (i : Fin n) (e : Z) :=
  dist (X₀ i.succ e) (O₀ e)

namespace Distances
variable (s : Distances V O₀ X₀ K) (pk : 2 ≤ K)

include s pk

theorem radius (e : Z) (i : Fin n) :
    K*(O₀ e).radius ≤ 2*rad O₀ X₀ i e := by
  have v := Node.small (dist_pos.mp (s.pos 0 e)).symm
  rw [dist_comm] at v
  unfold rad
  linarith only [s.later false e e rfl 0 i.succ (Fin.succ_pos i),
    mul_le_mul_of_nonneg_left v (by linarith only [pk] : 0 ≤ K)]

theorem height (e : Z) (i : Fin n) :
    (O₀ e).radius ≤ rad O₀ X₀ i e := by
  linarith only [s.radius pk e i,mul_le_mul_of_nonneg_right pk (O₀ e).pos.le]

theorem start (e : Z) (i : Fin n) (c : 0 ≤ C) (h : (O₀ e).Near C w x) :
    K*w ≤ C*rad O₀ X₀ i e := by
  linarith only [mul_le_mul_of_nonneg_left h.2.1 (by linarith only [pk] : 0 ≤ K),
    mul_le_mul_of_nonneg_left (s.radius pk e i) c]

theorem ring (e : Z) (i : Fin n) (c : 0 ≤ C) (h : (X₀ i.succ e).Near C w x) :
    Ring (O₀ e).center (rad O₀ X₀ i e) (rad O₀ X₀ i e) C w x :=
  Node.ring ⟨le_rfl,le_rfl⟩ (s.pos _ _) (s.height pk e i) c h

end Distances

end
end Voronoi.NodeRings
