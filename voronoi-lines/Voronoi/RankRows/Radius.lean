import Voronoi.RankRows.Center

/-!
# Ordered radii and per-pair reference points
-/

namespace Voronoi.RankRows

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {U Z β : Type} [MetricSpace U] {S : Finset U} {f : Levels S}
variable {E W : Finset Z} {x y u v z : Z} {a : Bool} {V : Bool → Z → β}
variable {n m b h D j₀ k₀ : ℕ} {i j : Fin n} {l t : Fin (b+1)}
variable {K H G : ℝ} {w : Node f → ℕ} {O : Z → U} {X : Fin n → Z → Node f}

def after (X : Fin n → Z → Node f) (cap : Strips.steps D b ≤ n) (i : Fin b) :=
  radius X cap i.succ

def gapSize (H G : ℝ) := G*(2*H+4)

theorem enough_gap (h : 1 ≤ H) (p : 1 ≤ G) : G ≤ gapSize H G :=
  le_mul_of_one_le_right (zero_le_one.trans p) (by linarith only [h])

theorem steps (c : Columns X V E w O H) (p : Setup U D H (gapSize H G))
    (cap : Strips.steps D b ≤ n) (pos : 1 ≤ G) :
    NodeRings.Steps V E O (after X cap) G := by
  refine ⟨fun _ _ _ => Node.pos _,?_,?_⟩
  · intro a x u y v eq i
    have d := c.centers p cap u v eq 0
    refine (mul_le_mul_of_nonneg_left d (zero_le_one.trans pos)).trans ?_
    rw [←mul_assoc]
    exact c.along p cap u (Fin.succ_pos i)
  intro a x u y v eq i j lt
  exact (mul_le_mul_of_nonneg_right (enough_gap p.near pos) (Node.pos _).le).trans
    (c.across p cap u v eq (Fin.succ_lt_succ_iff.mpr lt))

end
end Voronoi.RankRows
