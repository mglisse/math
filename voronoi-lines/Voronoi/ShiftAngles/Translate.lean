import Voronoi.ShiftAngles.Shift
import Voronoi.ContactOrder.Basic

/-!
# An origin giving comparable offsets at a tangent pair
-/

namespace Voronoi.ShiftAngles

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale Exposure Sectors
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k x y z u v a : S.label} {r s : Fin (S.k+2)} {V : Finset S.label}
variable {Y : Layout S} {safe : Safety S} {F : S.label → S.label → Prop}
variable {L : S.label → Site R3} {p : Polar.Parameters R3 q}
variable {f : Frame R3} {O P : R3} {o : Bool}
open Ribbon (Edges Rows)

open ContactOrder

variable {W : Finset S.label}

/-- From one contact move in the inward normal direction by one chord.
Every line missing the open ball stays at least one chord away. -/
def chord (S : Sample R3 (some d)) (W : Finset S.label) (i j : S.label) :=
  dist (S.Q W i) (S.Q W j)

def origin (S : Sample R3 (some d)) (W : Finset S.label) (i j : S.label) :=
  S.Q W i + chord S W i j • normal S W i

theorem chord_pos (h : S.Hit W i j) : 0 < chord S W i j := by
  have g : Recorded d S.L S.M S.X S.color := S.s.checks
  exact dist_pos.mpr (g.separate W h.mem i h.left j h.right h.ne)

theorem shift_dist (h : S.Hit W i j) :
    dist (origin S W i j) (S.Q W i) = chord S W i j := by
  rw [dist_eq_norm,origin,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (chord_pos h),norm_normal h.mem h.left,mul_one]

theorem inward (h : S.Hit W i j) (small : chord S W i j ≤ S.r W) :
    dist (S.X W) (origin S W i j) = S.r W-chord S W i j := by
  rw [dist_eq_norm,center h.mem i,origin,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr small),norm_normal h.mem h.left,
    mul_one]

theorem nearest (L : Site R3) (O X : R3) : dist O (L.foot O) ≤ dist O (L.foot X) := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_eq_norm,dist_eq_norm]
  exact L.closest O (L.station X)

theorem both (h : S.Hit W i j) (small : chord S W i j ≤ S.r W)
    (e : k = i ∨ k = j) :
    chord S W i j ≤ radius (start S) (origin S W i j) k ∧
    radius (start S) (origin S W i j) k ≤ 2*chord S W i j := by
  let O := origin S W i j
  rw [radius_start,dist_comm]
  have r : dist (S.X W) ((S.L k).foot (S.X W)) = S.r W := by
    rw [dist_eq_norm]
    exact (S.s.mark _ h.mem).radius _ (h.mem_of e)
  constructor
  · have g := (nearest (S.L k) (S.X W) O).trans (dist_triangle _ O _)
    rw [r,inward h small] at g
    linarith only [g]
  refine (nearest _ _ (S.X W)).trans ?_
  have z : dist (S.Q W i) (S.Q W k) ≤ chord S W i j := by
    rcases e with rfl|rfl
    · rw [dist_self]; exact dist_nonneg
    exact le_rfl
  change dist O (S.Q W k) ≤ _
  refine (dist_triangle _ (S.Q W i) _).trans ?_
  rw [shift_dist h,two_mul]
  exact add_le_add le_rfl z

theorem original (h : S.Hit W i j) (small : chord S W i j ≤ S.r W) :
    radius (start S) (origin S W i j) i < 4*radius (start S) (origin S W i j) j ∧
    radius (start S) (origin S W i j) j < 4*radius (start S) (origin S W i j) i := by
  obtain ⟨a,b⟩ := both h small (.inl rfl)
  obtain ⟨c,e⟩ := both h small (.inr rfl)
  constructor <;> linarith only [a,b,c,e,chord_pos h]

end
end Voronoi.ShiftAngles
