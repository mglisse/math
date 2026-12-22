import Voronoi.Aspect.Axis

/-!
# Pressure in the direction transverse to the pinned line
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

structure Push (U M N W : R3) (c θ d a b : ℝ) : Prop where
  size : ‖W‖ ∈ Set.Icc (1000000*c*θ*d) (100*θ*d)
  tip : |inner ℝ M W| ≤ 20*d*a
  across : inner ℝ U W = 0
  flat : inner ℝ U M = 0
  axis : |inner ℝ U (M-N)| ≤ 4*c*(a+b+θ*‖M-N‖)
  push : d*(2*a-200*b-200*c*(θ*‖M-N‖)) ≤ inner ℝ (M-N) W

theorem push_of_bounds (pc : 0 < c) (tiny : 1000*c ≤ 1) (pt : 0 < θ)
    (first : i ∈ S.M) (second : j ∈ S.M) (right : y ∈ j)
    (l : ‖S.Q j y-S.Q i x‖ ≤ S.d i)
    (axis : let Z := normal S i x-normal S j y
            let H := S.Q j y-S.Q i x
            let L := S.d i/S.r i+S.d i/S.r j+θ*‖Z‖
            |inner ℝ (S.L x).u Z| ≤ 4*c*L ∧ inner ℝ (normal S j y) H ≤ 4*c*c*S.d i*L)
    (w : Obstacle S θ c i x W) :
    Push (S.L x).u (normal S i x) (normal S j y) (Height.h (S.L x).u W)
      c θ (S.d i) (S.d i/S.r i) (S.d i/S.r j) := by
  let D := S.d i
  let U := (S.L x).u
  let M := normal S i x
  let V := normal S j y
  let H := S.Q j y-S.Q i x
  let A := D/S.r i
  let B := D/S.r j
  let T := θ*‖M-V‖
  have pd : 0 < D := S.positive_d _ first
  have pr := S.positive_r _ first
  have pq := S.positive_r _ second
  have pa : 0 < A := div_pos pd pr
  have pb : 0 < B := div_pos pd pq
  have pt : 0 ≤ T := mul_nonneg pt.le (norm_nonneg _)
  have a : 3*D*A ≤ inner ℝ M W := by
    apply le_of_mul_le_mul_left _ pr
    change _ ≤ S.r i*inner ℝ (normal S i x) W
    unfold A D
    linarith only [w.power.1,congrArg (fun z => S.d i*z) (mul_div_cancel₀ (S.d i) pr.ne')]
  have b : inner ℝ M W ≤ 20*D*A := by
    apply le_of_mul_le_mul_left _ pr
    change S.r i*inner ℝ (normal S i x) W ≤ _
    unfold A D
    linarith only [w.power.2,congrArg (fun z => S.d i*z) (mul_div_cancel₀ (S.d i) pr.ne')]
  refine ⟨w.size,?_,Height.right (S.L x).unit _,normal_orth _ _ _,axis.1,?_⟩
  · rw [Height.horizontal,inner_sub_right,real_inner_smul_right,
      real_inner_comm (S.L x).u,normal_orth,mul_zero,sub_zero,
      abs_of_nonneg ((by positivity : 0 ≤ 3*D*A).trans a)]
    exact b
  have outside : inner ℝ V W-33*inner ℝ V H ≤ 100*D*B := by
    apply le_of_mul_le_mul_left _ pq
    have e := w.outside _ second _ right l
    rw [inner_sub_right,real_inner_smul_right] at e
    unfold B V D H
    linarith only [e,congrArg (fun z => S.d i*z) (mul_div_cancel₀ (S.d i) pq.ne')]
  have h : inner ℝ V H ≤ 4*c*c*D*(A+B+T) := axis.2
  have small : inner ℝ V H ≤ c*D*(A+B+T) := by
    have e : 4*c ≤ 1 := by linarith only [tiny,pc]
    linarith only [h,mul_le_mul_of_nonneg_right e
      (mul_pos (mul_pos pc pd) (add_pos_of_pos_of_nonneg (add_pos pa pb) pt)).le]
  have z : Height.z U W * inner ℝ (M-V) U ≤ 34*D*(4*c*(A+B+T)) := by
    rw [real_inner_comm U]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((Height.z_bound (S.L x).unit _).trans w.length)
      axis.1 (abs_nonneg _) (by positivity)
  change D*(2*A-200*B-200*c*T) ≤ inner ℝ (M-V) (Height.h U W)
  rw [Height.horizontal,inner_sub_right,real_inner_smul_right,inner_sub_left]
  linarith only [a,z,outside,small,mul_nonneg (mul_pos pc pd).le pt,mul_pos pd pb,
    mul_pos pd pa,mul_le_mul_of_nonneg_right tiny (mul_pos pd pa).le,
    mul_le_mul_of_nonneg_right tiny (mul_pos pd pb).le]

theorem Comparison.push (p : Comparison S N θ c i j x y)
    (w : Obstacle S θ c i x W) :
    Push (S.L x).u (normal S i x) (normal S j y) (Height.h (S.L x).u W)
      c θ (S.d i) (S.d i/S.r i) (S.d i/S.r j) := by
  refine push_of_bounds p.pc p.tiny p.beam.pt p.first p.second p.right ?_ p.axis w
  rw [← dist_eq_norm]
  refine ((expanded p.beam.pt _ _).trans p.near).trans ?_
  have e : c ≤ 1 := by linarith only [p.tiny,p.pc]
  exact mul_le_of_le_one_left (S.positive_d _ p.first).le (mul_le_one₀ e p.pc.le e)

end
end Voronoi.Aspect
