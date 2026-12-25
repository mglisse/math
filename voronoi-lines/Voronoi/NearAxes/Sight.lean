import Voronoi.NearAxes.Range

/-!
# A shifted window around the core contact pair
-/

namespace Voronoi.NearAxes

open Finset Exponent Exponent.Count Exponent.Nearest Angular Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k : Finset S.label} {x y u v : S.label}
variable {c t r A C : ℝ} {X V B O : R3} {f : Frame R3} {o : Bool}
variable {p : Polar.Parameters R3 q} {w : S.label → Bool}

def Close (S : Sample R3 (some d)) (i : Finset S.label) (x y : S.label) (O N : R3)
    (c t : ℝ) :=
  ∀ l, l = x ∨ l = y → dist (point S l i) (O,N) ≤ 8*c*t

theorem Close.coord (w : Close S i x y O f.N c t) (e : u = x ∨ u = y) :
    ‖S.Q i u-O‖ ≤ 8*c*t ∧ ‖normal S i u-f.N‖ ≤ 8*c*t := by
  have g := w u e
  unfold ContactOrder.point at g
  rwa [Prod.dist_eq,dist_eq_norm,dist_eq_norm,max_le_iff] at g

theorem ray (a : Seen S i j x y c) (band : ContactOrder.band S)
    (w : Close S i x y O f.N c (len S i j x)) (dir : ‖heading S i j x-f.T‖ ≤ 5*c) :
    Ray f c (len S i j x) (S.r j) (S.X j-O) := by
  refine ⟨a.pos,a.cap,band _ a.hit.mem,?_⟩
  have e : S.X j - O - S.r j • f.N - len S i j x • f.T =
      (S.Q i x - O + S.r j • (normal S i x - f.N)) +
      (move S i j x - len S i j x • f.T) := by
    rw [move,sub_smul,smul_sub,residual a.core.mem]
    abel
  rw [e]
  obtain ⟨l,u⟩ := w.coord (f:=f) (.inl rfl)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (near a dir)).trans ?_)
  rw [norm_smul,Real.norm_of_nonneg (S.positive_r _ a.hit.mem).le]
  linarith only [l,u,mul_le_mul_of_nonneg_right (band _ a.hit.mem).2
    (norm_nonneg (normal S i x-f.N)),mul_pos (a.pos.trans_le a.cap) a.pos]

theorem sight (a : Seen S i j x y c) (band : ContactOrder.band S) (g : Fine p c)
    (w : Close S i x y O f.N c (len S i j x)) (dir : ‖heading S i j x-f.T‖ ≤ 5*c)
    (lo : A ≤ len S i j x/8) (hi : 8*len S i j x ≤ C) :
    Sectors.Sight (here S O) p f A C j x y := by
  refine at_origin (ray a band w dir) g a.hit ?_ lo hi
  intro l m
  rw [dist_eq_norm]
  linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q j l) (S.Q i l) O,
    a.small l m,(w.coord (f:=f) m).1,mul_pos g.pos a.pos]

end
end Voronoi.NearAxes
