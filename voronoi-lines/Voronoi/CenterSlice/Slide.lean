import Voronoi.CenterSlice.Projection

/-!
# Sliding a center toward its contact preserves a supporting point
-/

namespace Voronoi.CenterSlice

open Finset Exponent Exponent.Mixed
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}

theorem score_mix (D : Site E) (X Y : E) (t : ℝ) :
    D.score (mix X Y t) = t*D.score X+(1-t)*D.score Y -
      t*(1-t)*(D.station X-D.station Y)^2/2 := by
  simp only [Site.score,Site.station,mix,inner_add_right,real_inner_smul_right]
  ring

theorem at_foot (D F : Site E) (X : E) : F.score (D.foot X) ≤ D.score (D.foot X) := by
  have g : D.residual (D.foot X) = 0 := by simp [Site.residual,Site.foot]
  have h := D.distance (D.foot X)
  rw [g,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  linarith only [h,F.distance (D.foot X),sq_nonneg ‖F.residual (D.foot X)‖]

theorem slide (D F : Site E) (X : E) (p : 0 < t) (u : t ≤ 1) :
    t*(D.score X-F.score X) ≤
      D.score (mix X (D.foot X) t)-F.score (mix X (D.foot X) t) := by
  rw [score_mix,score_mix,show D.station (D.foot X) = D.station X from D.station_at _]
  have l := sub_nonneg.mpr u
  linarith only [mul_le_mul_of_nonneg_left (at_foot D F X) l,
    mul_nonneg (mul_nonneg p.le l) (sq_nonneg (F.station X-F.station (D.foot X)))]

theorem Top.slide (w : Top A B i X) (p : 0 < t) (u : t ≤ 1) :
    Top A B i (mix X ((A i).foot X) t) := by
  refine ⟨fun k d => sub_pos.mp ?_,fun j => sub_nonneg.mp ?_⟩
  · exact (mul_pos p (sub_pos.mpr (w.left k d))).trans_le (CenterSlice.slide _ _ _ p u)
  exact (mul_nonneg p.le (sub_nonneg.mpr (w.right j))).trans (CenterSlice.slide _ _ _ p u)

theorem Top.lower (w : Top A B i X) (y : inner ℝ ((A i).foot X) N < H)
    (x : H ≤ inner ℝ X N) :
    ∃ Z, inner ℝ Z N = H ∧ Supports A B i Z ((A i).foot X) := by
  let Q := (A i).foot X
  have d := sub_pos.mpr (y.trans_le x)
  let t := (H-inner ℝ Q N)/(inner ℝ X N-inner ℝ Q N)
  have p := div_pos (sub_pos.mpr y) d
  have u : t ≤ 1 := (div_le_one d).mpr (sub_le_sub x le_rfl)
  have eq : (A i).foot (mix X Q t) = Q := by
    have a : (A i).station Q = (A i).station X := (A i).station_at _
    have b : (A i).station (mix X Q t) = (A i).station X := by
      unfold Site.station at a ⊢
      unfold mix
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,a]
      ring
    exact congrArg (A i).atStation b
  refine ⟨mix X Q t,?_,?_⟩
  · rw [dot_mix]
    have g : t*(inner ℝ X N-inner ℝ Q N) = H-inner ℝ Q N := div_mul_cancel₀ _ d.ne'
    linarith only [g]
  have r := (w.slide p u).foot
  rw [eq] at r
  exact r

end
end Voronoi.CenterSlice
