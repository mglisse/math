import Voronoi.Exponent.LocalTest
import Voronoi.Exponent.Separated

/-!
# Witnesses near a short arc

A short vertical interval in §7 and a parabolic arc in §10 both
provide the same kind of outer witnesses. The error tolerance is
chosen after a finite list of radial parameters.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f : Frame E} {O T U W X : E}
variable {h t v a b c K δ σ ξ η : ℝ}

def Along (O T X : E) (t δ : ℝ) : Prop := ‖X-O-t • T‖ ≤ δ*t

def Arc (O U W X : E) (h σ : ℝ) : Prop :=
  ‖X - (O + h • U + h^2 • W)‖ ≤ σ

theorem Arc.along (p : Arc O U W X h σ) (dir : U = v • T) (ph : 0 < h)
    (curve : h*‖W‖ ≤ δ*v/2) (small : σ ≤ δ*(h*v)/2) :
    Along O T X (h*v) δ := by
  rw [dir] at p
  have eq : X-O-(h*v) • T = X-(O+h • (v • T)+h^2 • W)+h^2 • W := by
    rw [smul_smul]; abel
  unfold Along
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg h)]
  unfold Arc at p
  linarith only [p,small,mul_le_mul_of_nonneg_left curve ph.le]

theorem Along.slice (h : Along O f.T X t δ) (pt : 0 < t) (small : δ ≤ 1/2)
    (target : 4*δ ≤ ξ) : ∃ u ∈ Icc (t/2) (2*t), Slice f O u ξ X := by
  let u := inner ℝ (X-O) f.T
  have e := (axis_bound f.normT _).trans h
  rw [inner_sub_left,real_inner_smul_left,f.TT,mul_one] at e
  have d : |u-t| ≤ t/2 := e.trans (by linarith only [mul_le_mul_of_nonneg_right small pt.le])
  have ht : u ∈ Icc (t/2) (2*t) :=
    ⟨by linarith only [(abs_le.mp d).1],by linarith only [(abs_le.mp d).2,pt]⟩
  refine ⟨u,ht,rfl,?_⟩
  have eq : X-O-u • f.T = X-O-t • f.T - (u-t) • f.T := by rw [sub_smul]; abel
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,f.normT,mul_one]
  have z : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) pt
  unfold Along at h
  change |u-t| ≤ δ*t at e
  linarith only [h,e,mul_le_mul target ht.1 (half_pos pt).le
    ((show 0 ≤ 4*δ by positivity).trans target)]

theorem Along.coordinates (p : Along O T X t δ) (pt : 0 < t)
    (dir : Transverse f T a b) (target : 4*δ ≤ a*ξ) (tiny : ξ ≤ 1) :
    ∃ u ∈ Icc (t/2) (2*t), ∃ y x : ℝ, |y| ≤ ξ*u ∧ |x| ≤ ξ*u ∧
      X = O + disp f T u y x := by
  let u := a⁻¹ * inner ℝ f.T (X-O)
  let y := inner ℝ f.N (X-O) - b*u
  let x := inner ℝ f.e (X-O)
  have eq : X = O + disp f T u y x := by
    change X = O + disp f T _ _ _
    rw [read_all dir,add_sub_cancel]
  have close : ‖disp f T (u-t) y x‖ ≤ δ*t := by
    have d : disp f T (u-t) y x = X-O-t • T := by
      conv_rhs => lhs; lhs; rw [eq]
      rw [add_sub_cancel_left,disp,disp,sub_smul]
      abel
    rwa [d]
  have et := (axis_bound f.normT _).trans close
  have ey := (axis_bound f.normN _).trans close
  have ex := (axis_bound f.norme _).trans close
  rw [real_inner_comm,read_R dir,abs_mul,abs_of_pos dir.pos] at et
  rw [real_inner_comm,read_N dir] at ey
  rw [real_inner_comm,read_e dir] at ex
  have err : |u-t| ≤ ξ*t/4 := by
    apply le_of_mul_le_mul_right _ dir.pos
    linarith only [et,mul_le_mul_of_nonneg_right target pt.le]
  have e : |u-t| ≤ t/4 := err.trans (by linarith only [mul_le_of_le_one_left pt.le tiny])
  have ht : u ∈ Icc (t/2) (2*t) :=
    ⟨by linarith only [(abs_le.mp e).1,pt],by linarith only [(abs_le.mp e).2,pt]⟩
  have pe : 0 ≤ ξ := nonneg_of_mul_nonneg_left
    (by linarith only [err,abs_nonneg (u-t)] : 0 ≤ ξ*t) pt
  have pe' := mul_le_mul_of_nonneg_right
    (target.trans (mul_le_of_le_one_left pe dir.small)) pt.le
  have pu := mul_le_mul_of_nonneg_left ht.1 pe
  refine ⟨u,ht,y,x,?_,by linarith only [pe',pu,ex,mul_nonneg pe pt.le],eq⟩
  have ry := abs_sub ((u-t)*b+y) ((u-t)*b)
  rw [add_sub_cancel_left,abs_mul] at ry
  have r := mul_le_mul err dir.normal (abs_nonneg _) (by positivity)
  linarith only [ey,ry,r,pe',pu]

variable {α : Type*} {S : α → Site E} {V : Finset α} {i j : α}

theorem Along.hit (p : Along O T X t δ) (pt : 0 < t)
    (dir : Transverse f T a b) (target : 4*δ ≤ a*ξ) (tiny : ξ ≤ 1)
    (win : PairWin s S V i j X) :
    ∃ u ∈ Icc (t/2) (2*t), ∃ y, Hit s f O T S V i j ξ u y := by
  obtain ⟨u,hu,y,x,hy,hx,eq⟩ := p.coordinates pt dir target tiny
  exact ⟨u,hu,y,hy,x,hx,eq ▸ win⟩

end Voronoi.Exponent.Local
