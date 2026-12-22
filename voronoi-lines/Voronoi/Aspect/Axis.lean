import Voronoi.Aspect.Obstacle

/-!
# Two nearby points on the first winning line control motion along that line
-/

namespace Voronoi.Aspect

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {z z' : S.label}
open Breadth
open Bundle (stretch expanded projection station_step measured translate perpendicular)
variable {m l₀' : ℕ}

structure Comparison (S : Sample R3 χ) (N : R3) (θ c : ℝ)
    (i j : Finset S.label) (x y : S.label) : Prop where
  beam : AtMark S N θ c i
  pc : 0 < c
  tiny : 1000*c ≤ 1
  first : i ∈ S.M
  second : j ∈ S.M
  left : x ∈ i
  right : y ∈ j
  near : dist (stretch N θ (S.Q j y)) (stretch N θ (S.Q i x)) ≤ c*c*S.d i

private theorem numeric (pc : 0 < c) (tiny : 1000*c ≤ 1) (pd : 0 < D)
    (pa : 0 < A) (pb : 0 < B) {T : ℝ} (pt : 0 ≤ T)
    (m : s ≤ c*c*D*A) (d : h ≤ s+c*c*D*(a+2*T))
    (r : c*D*a ≤ h+2*c*c*D*B) :
    a ≤ 4*c*(A+B+T) ∧ h ≤ 4*c*c*D*(A+B+T) := by
  have k : a ≤ 4*c*(A+B+T) := by
    have e : (1-c)*a ≤ c*(A+2*B+2*T) := by
      apply le_of_mul_le_mul_left _ (mul_pos pc pd)
      linarith only [m,d,r]
    by_contra! b
    have aa : 0 ≤ a := (mul_nonneg (by positivity : 0 ≤ 4*c)
      (add_nonneg (add_nonneg pa.le pb.le) pt)).trans b.le
    have v := mul_le_mul_of_nonneg_right tiny aa
    linarith only [v,e,b,mul_pos pc pa,mul_pos pc pb,mul_nonneg pc.le pt]
  have z : a ≤ A+B+T := by
    linarith only [k,mul_le_mul_of_nonneg_right tiny (add_nonneg (add_nonneg pa.le pb.le) pt),
      pa,pb,pt]
  refine ⟨k,?_⟩
  have u := mul_pos (mul_pos pc pc) pd
  linarith only [d,m,mul_le_mul_of_nonneg_left z u.le,mul_pos u pa,mul_pos u pb,mul_nonneg u.le pt]

theorem Comparison.axis (p : Comparison S N θ c i j x y) :
    let Z := normal S i x-normal S j y
    let H := S.Q j y-S.Q i x
    let L := S.d i/S.r i+S.d i/S.r j+θ*‖Z‖
    |inner ℝ (S.L x).u Z| ≤ 4*c*L ∧ inner ℝ (normal S j y) H ≤ 4*c*c*S.d i*L := by
  let Z := normal S i x-normal S j y
  let H := S.Q j y-S.Q i x
  let U := (S.L x).u
  let D := S.d i
  let A := D/S.r i
  let B := D/S.r j
  have pc := p.pc
  have pt := p.beam.pt
  have pd : 0 < D := S.positive_d _ p.first
  have pr := S.positive_r _ p.first
  have pq := S.positive_r _ p.second
  have u : ‖U‖ = 1 := (S.L x).unit
  have h : ‖H‖ ≤ c*c*D := by
    unfold H
    rw [← dist_eq_norm]
    exact (expanded pt _ _).trans p.near
  have h₀ : ‖H‖ ≤ c*D := by
    linarith only [h,mul_le_mul_of_nonneg_right p.tiny (mul_pos pc pd).le,mul_pos pc pd]
  have h₁ : ‖Height.h U H‖ ≤ 2*θ*(c*c*D) := by
    have l := projection u p.beam.unit H
    have z := (perpendicular (N:=N) pt (S.Q j y) (S.Q i x)).trans
      (mul_le_mul_of_nonneg_left p.near pt.le)
    change ‖Height.h N H‖ ≤ θ*(c*c*D) at z
    linarith only [l,z,mul_le_mul (p.beam.dir _ p.left) h
      (norm_nonneg _) pt.le]
  refine numeric p.pc p.tiny pd (div_pos pd pr) (div_pos pd pq)
    (mul_nonneg pt.le (norm_nonneg Z)) (s:=inner ℝ (normal S i x) H) ?_ ?_ ?_
  · apply le_of_mul_le_mul_left _ pr
    have t : 2*S.r i*inner ℝ (normal S i x) H ≤ ‖H‖^2 :=
      support p.first p.left j y
    linarith only [t,pow_le_pow_left₀ (norm_nonneg _) h₀ 2,
      congrArg (fun z => c*c*D*z) (mul_div_cancel₀ D pr.ne'),sq_nonneg (c*D)]
  · have l := Height.split U H
    have g : inner ℝ Z H = inner ℝ Z (Height.h U H) + Height.z U H*inner ℝ U Z := by
      rw [real_inner_comm Z U,← real_inner_smul_right,← inner_add_right,l]
    have w := (abs_real_inner_le_norm Z (Height.h U H)).trans
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    have r := mul_le_mul_of_nonneg_right ((Height.z_bound u H).trans h) (abs_nonneg (inner ℝ U Z))
    rw [← abs_mul] at r
    change inner ℝ (normal S j y) H ≤ inner ℝ (normal S i x) H+
      c*c*D*(|inner ℝ U Z|+2*(θ*‖Z‖))
    have e : inner ℝ Z H = inner ℝ (normal S i x) H-inner ℝ (normal S j y) H :=
      inner_sub_left _ _ _
    linarith only [e,g,(abs_le.mp w).1,(abs_le.mp r).1]
  have bound (a : ℝ) (e : |a| = c*D) :
      a*inner ℝ (normal S j y) U ≤ inner ℝ (normal S j y) H+2*c*c*D*B := by
    have z := test_shift p.second p.right x i a
    rw [← neg_sub (S.Q j y)] at z
    change 2*S.r j*inner ℝ (normal S j y) (-H+a • U) ≤ ‖-H+a • U‖^2 at z
    rw [inner_add_right,inner_neg_right,real_inner_smul_right] at z
    have l := norm_add_le (-H) (a • U)
    rw [norm_neg,norm_smul,Real.norm_eq_abs,e,u,mul_one] at l
    have v : ‖-H+a • U‖ ≤ 2*c*D := by linarith only [l,h₀]
    apply le_of_mul_le_mul_left _ pq
    unfold B
    linarith only [z,pow_le_pow_left₀ (norm_nonneg _) v 2,
      congrArg (fun z => c*c*D*z) (mul_div_cancel₀ D pq.ne')]
  change c*D*|inner ℝ (S.L x).u (normal S i x-normal S j y)| ≤ _
  rw [inner_sub_right,normal_orth,zero_sub,abs_neg,real_inner_comm]
  rcases le_total 0 (inner ℝ (normal S j y) (S.L x).u) with t|t
  · rw [abs_of_nonneg t]
    exact bound _ (abs_of_pos (mul_pos pc pd))
  rw [abs_of_nonpos t,mul_neg,← neg_mul]
  exact bound _ ((abs_neg _).trans (abs_of_pos (mul_pos pc pd)))

end
end Voronoi.Aspect
