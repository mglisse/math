import Voronoi.Axial.Segment

/-!
# An ordered comparison throughout a long station segment
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

open Set

structure Arrow (f : Frame E) (i j : Site E) (θ η : ℝ) (ε : ℝ := tol) : Prop where
  ni : ‖i.u-f.e‖ ≤ η
  nj : ‖j.u-f.e‖ ≤ η
  ti : |inner ℝ i.u f.N| ≤ ε*θ
  tj : |inner ℝ j.u f.N| ≤ ε*θ
  su : ∀ t ∈ Icc (θ/4) (4*θ), f.Stable (i.u-j.u) t
  sp : ∀ t ∈ Icc (θ/4) (4*θ), f.Stable (i.p-j.p) t
  order : 0 < view f θ (i.u-j.u)

theorem Arrow.widen (F : Arrow f i j θ η ε) (pos : 0 < θ) (tiny : ε ≤ tol) :
    Arrow f i j θ η :=
  ⟨F.ni,F.nj,F.ti.trans (mul_le_mul_of_nonneg_right tiny pos.le),
    F.tj.trans (mul_le_mul_of_nonneg_right tiny pos.le),F.su,F.sp,F.order⟩

namespace Arrow
variable (F : Arrow f i j θ η)
include F

theorem higher (pos : 0 < θ) (tiny : η ≤ tol) : Angular.Higher f i j θ := by
  have v : tol ≤ Angular.η := by norm_num [tol,Angular.η]
  have u := mul_le_mul_of_nonneg_right v pos.le
  exact ⟨⟨F.ni.trans (tiny.trans v),F.ti.trans u⟩,⟨F.nj.trans (tiny.trans v),F.tj.trans u⟩,
    F.su,F.sp,by rw [← view_eq]; exact F.order⟩

theorem order_at (pos : 0 < θ) (tiny : η ≤ tol) (size : 4*θ ≤ 1) (ht : t ∈ Icc (θ/4) (4*θ)) :
    0 < view f t (i.u-j.u) := by
  rw [view_eq]
  apply (F.higher pos tiny).all pos size ht
  rw [abs_zero]
  exact mul_nonneg (by norm_num [Angular.σ₀]) (by linarith only [pos,ht.1])

theorem segment (Q : Pose f c θ r θ y η) (P : Pose f c θ ρ t x η)
    (large : 4*r ≤ ρ) (hs : s ∈ uIcc (c.station (r • f.V θ y)) (c.station (ρ • f.V t x)))
    (pi : ‖i.p‖ ≤ tol*r*θ) (pj : ‖j.p‖ ≤ tol*r*θ) :
    let Z := c.parallel (c.residual (ρ • f.V t x)) s
    i.score Z = j.score Z → 0 < inner ℝ (i.foot Z - j.foot Z) c.u := by
  have e : c.parallel (c.residual (ρ • f.V t x)) s =
      ρ • f.V t x + (s-c.station (ρ • f.V t x)) • c.u := by
    unfold Site.parallel Site.residual Site.foot Site.atStation
    module
  obtain ⟨R,v,w,z,S,hv,bound⟩ := P.chart_move (P.shift_bound Q large hs)
  dsimp only
  rw [e,z]
  have scale : tol*r*θ ≤ 100*tol*R*v := by
    have d : r*θ ≤ ρ*t := by
      linarith only [mul_le_mul_of_nonneg_right large P.pos.le,
        mul_le_mul_of_nonneg_left P.time.1 P.pr.le,mul_pos Q.pr P.pos]
    unfold tol
    linarith only [d,bound,mul_pos P.pr P.pt]
  have tilt : tol*θ ≤ 100*tol*v := by unfold tol; linarith only [hv.1,P.pos]
  have W : Pair f v R w η (100*tol) i j :=
    ⟨S,⟨F.ni,F.ti.trans tilt,pi.trans scale⟩,⟨F.nj,F.tj.trans tilt,pj.trans scale⟩,
      F.su _ hv,F.order_at P.pos P.cap P.size hv⟩
  exact fun eq => W.sweep (F.sp _ hv) eq P.near

end Arrow

end
end Voronoi.Axial
