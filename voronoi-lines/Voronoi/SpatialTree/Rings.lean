import Voronoi.SpatialTree.Select

/-!
# Removing the height of the common center
-/

namespace Voronoi.SpatialTree

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors
open scoped Classical
noncomputable section

variable {E ι α β γ δ : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {K a b R : ℝ} {D B h n m t u j k r : ℕ}

structure Ring (O : E) (l u C d : ℝ) (X : E) : Prop where
  size : d ≤ C*u
  lo : l ≤ dist X O + 3*d
  hi : dist X O ≤ u + 3*d

namespace Node

variable {f : Levels S} {A B C : Node f}

def Near (A : Node f) (C d : ℝ) (X : E) :=
  A.radius ≤ d ∧ 2*d ≤ C*A.radius ∧ dist X A.center ≤ 3*d

theorem ring {l u C d : ℝ} {O : Node f}
    (m : dist A O ∈ Set.Icc l u) (p : 0 < l) (po : O.radius ≤ l)
    (pc : 0 ≤ C) (h : Near A C d x) : Ring O.center l u C d x := by
  have far := lt_of_lt_of_le p m.1
  have q := (small (dist_pos.mp far)).trans (mul_le_mul_of_nonneg_left m.2 (by norm_num))
  obtain ⟨l₀,u₀⟩ := m
  rw [dist_nodes] at l₀ u₀
  refine ⟨by linarith only [h.2.1,mul_le_mul_of_nonneg_left q pc],?_,?_⟩
  · rcases le_max_iff.mp l₀ with v|v
    · linarith only [v,h.2.2,dist_triangle_left A.center O.center x,
        dist_comm x A.center,dist_comm x O.center]
    rw [le_abs] at v
    rcases v with v|v <;> linarith only [v,po,h.1,A.pos,O.pos,dist_nonneg (x:=x) (y:=O.center)]
  linarith only [(max_le_iff.mp u₀).1,dist_triangle x A.center O.center,h.2.2]

theorem rings {w : Node f → ℕ} (o : Branches.Traversal w) [Fintype γ] [Nonempty γ]
    {a : Fin n → γ → Node f} (ordered : ∀ i j, i < j → ∀ u v, w (a i u) < w (a j v))
    (p : 2 ≤ K) (pack : Packing (E × ℝ) (64*K+2) D) (size : amount 0 D (k+1) ≤ n) :
    ∃ Z : E, ∃ d : Annuli k K, ∃ b : Fin k → Fin n, ∀ t u, ∀ {C L : ℝ}, 0 ≤ C →
      ∀ x, Near (a (b t) u) C L x → Ring Z (d.lo t) (d.hi t) C L x := by
  obtain ⟨O,d,b,g⟩ := select o ordered (by linarith only [p] : 0 < K) pack size
  let e : Annuli k K :=
    ⟨d.core,fun t => d.lo t.succ,fun t => d.hi t.succ,d.core_pos,
      fun t => d.lo_pos _,fun t => d.valid _,fun t => d.near _,
      fun _ _ h => d.gaps (Fin.succ_lt_succ_iff.mpr h)⟩
  let X := a (b 0) (Classical.arbitrary γ)
  have z : dist X O ∈ Set.Icc (d.lo 0) (d.hi 0) := g _ _
  have s := small (dist_pos.mp ((d.lo_pos 0).trans_le z.1)).symm
  have l : O.radius ≤ K*d.hi 0 := by
    linarith only [s,dist_comm X O,z.2,mul_le_mul_of_nonneg_right p
      ((d.lo_pos 0).trans_le (d.valid 0)).le]
  exact ⟨O.center,e,fun t => b t.succ,fun t u _ _ h x k =>
    ring (g t.succ u) (d.lo_pos _) (l.trans (d.gaps (Fin.succ_pos t))) h k⟩

end Node

end
end Voronoi.SpatialTree
