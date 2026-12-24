import Voronoi.Cylinder.Later

/-!
# Changing the axis at a bounded distance from the reference point
-/

namespace Voronoi.Cylinder

open Exponent Departure
open Axial (view)
open scoped Classical
noncomputable section

variable {f g : Frame R3} {a b c d i j k l : Site R3}
variable {O Z X Y P Q u v : R3}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}

theorem difference (f g : Frame R3) (x t : ℝ) (pt : 0 < t)
    (north : ‖g.N-f.N‖ ≤ 2*cap*t) (east : ‖g.T-f.T‖ ≤ 2*cap) (thin : |x| ≤ cap*t) :
    ‖f.V t x-g.V t 0‖ ≤ 5*cap*t := by
  have e : f.V t x-g.V t 0 = (f.N-g.N) + t • (f.T-g.T) + x • f.e := by
    unfold Frame.V; module
  rw [e]
  refine (norm_add_le ..).trans ?_
  have h := norm_add_le (f.N-g.N) (t • (f.T-g.T))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pt,norm_sub_rev f.N,norm_sub_rev f.T] at h
  rw [norm_smul,Real.norm_eq_abs,f.norme]
  linarith only [north,mul_le_mul_of_nonneg_left east pt.le,thin,h]

namespace Contact
variable (h : Contact f O S i j X t x r)
variable (north : ‖g.N-f.N‖ ≤ 2*cap*t) (east : ‖g.T-f.T‖ ≤ 2*cap)
variable (near : ‖Z-O‖ ≤ S) (base : ‖i.residual Z‖ ≤ 500*slack*(r*t))
variable (axis : S*‖i.u-g.e‖ ≤ 18*slack*(r*t))
include h north east near base axis

theorem shift :
    ‖X-Z-travel i Z X • g.e-r • g.V t 0‖ ≤ 4*(accuracy*(r*t)) := by
  have e : X-Z-travel i Z X • g.e-r • g.V t 0 =
      r • (f.V t x-g.V t 0) + travel i Z X • (i.u-g.e) - i.residual Z := by
    rw [smul_sub,← h.eq,smul_sub,← travel_eq]
    unfold Site.residual; abel
  rw [e]
  refine (norm_sub_le ..).trans ?_
  have w := norm_add_le (r • (f.V t x-g.V t 0)) (travel i Z X • (i.u-g.e))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h.pr] at w
  have d := difference f g x t h.pt north east h.thin
  have v := mul_le_mul_of_nonneg_right margin h.pw.le
  have b : 100*cap = accuracy := by unfold cap; ring
  linarith only [base,axis,w,mul_le_mul_of_nonneg_left d h.pr.le,
    mul_le_mul_of_nonneg_right (h.travel_bound near) (norm_nonneg (i.u-g.e)),
    v,congrArg (fun z => z*(r*t)) b,mul_pos pos h.pw]

theorem coords (ph : 0 < η) (budget : S*η ≤ 18*slack*(r*t)) :
    ∃ s ∈ Set.Icc (t/4) (4*t), ∃ ρ y : ℝ, X-Z = ρ • g.V s y ∧
      0 < ρ ∧ |η*y| ≤ 1000*tolerance*s ∧ 4*(accuracy*(r*t)) ≤ tolerance*ρ*s ∧
      Axial.Limit (4*S) η (1000*tolerance) s ρ y := by
  let w := accuracy*(r*t)
  let D := travel i Z X
  have d : ‖X-Z-D • g.e-r • g.V t 0‖ ≤ 4*w := h.shift north east near base axis
  obtain ⟨s,hs,ρ,y,eq,p,_,z⟩ :=
    rebase h.pr h.pt h.top tuned.pos (tuned.tiny.trans (by norm_num [Axial.tol]))
      (mul_pos accurate h.pw).le (by unfold accuracy; linarith)
      (by rw [abs_zero]; have := h.pt; have := tuned.pos; positivity) d
  let m := y+D/ρ
  have e : X-Z = ρ • g.V s m := by
    unfold m
    rw [← sub_add_cancel (X-Z) (D • g.e),eq,Frame.V,Frame.V,add_smul y (D/ρ),
      ← add_assoc,smul_add ρ _ ((D/ρ) • g.e),smul_smul ρ (D/ρ),mul_div_cancel₀ _ p.ne']
  have b : |ρ*m| ≤ 4*S := by
    have q : |inner ℝ (X-Z-D • g.e-r • g.V t 0) g.e| ≤ 4*w :=
      (abs_real_inner_le_norm (X-Z-D • g.e-r • g.V t 0) g.e).trans
      (by rw [g.norme,mul_one]; exact d)
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,g.ee,g.Ve,
      mul_zero,sub_zero,mul_one,e,real_inner_smul_left,g.Ve] at q
    have v : |D| ≤ 2*S := h.travel_bound near
    have sc : 4*w ≤ S := by
      unfold w
      rw [← mul_assoc]
      exact (mul_le_of_le_one_left h.pw.le
        (show 4*accuracy ≤ 1 from by have k := tiny; unfold tol at k; linarith only [k])).trans h.reach
    rw [abs_le] at v q ⊢
    constructor <;> linarith only [v.1,v.2,q.1,q.2,sc,h.ps]
  have c : η*(4*S) ≤ 1000*tolerance*ρ*s := by
    linarith only [budget,z,mul_le_mul_of_nonneg_right margin h.pw.le,
      mul_le_mul_of_nonneg_right small h.pw.le,mul_pos pos h.pw]
  refine ⟨s,hs,ρ,m,e,p,?_,z,.inr ⟨b,c⟩⟩
  apply le_of_mul_le_mul_left _ p
  rw [abs_mul,abs_of_pos p] at b
  rw [abs_mul,abs_of_pos ph]
  linarith only [c,mul_le_mul_of_nonneg_left b ph.le]

end Contact

end
end Voronoi.Cylinder
