import Voronoi.Transverse.Inclination

/-!
# From comparisons of different pairs to a common mixed chart
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

open Height

def span₀ (K B : ℝ) := span K B+403
def C₀ (K B : ℝ) := 2*span₀ K B+403
def H₀ (K B : ℝ) := 2*C₀ K B+1000
def c₀ (η : ℝ) := η/100
def gap (K η B : ℝ) := 4*(1+B*speed K B)/η

theorem span_pos (t : Ratios K η ε B) : 0 < span₀ K B := by
  have e := t.pk
  have a : 0 < B := one_pos.trans_le t.big
  unfold span₀ span
  positivity

theorem radius_gap (h : Pose S i) :
    |‖S.X i‖-S.r i| ≤ 201*S.d i := by
  obtain ⟨x,hx,_,_,_⟩ := (S.s.mark _ h.mem).attained
  have v := (S.s.mark _ h.mem).radius _ hx
  change ‖S.X i-S.Q i x‖ = S.r i at v
  have z := abs_norm_sub_norm_le (S.X i) (S.X i-S.Q i x)
  rw [v,sub_sub_cancel] at z
  exact z.trans (h.size x hx)

theorem station_bound (u : ‖N‖ = 1) (X : R3) (a : Site R3) :
    ‖a.foot X‖ ≤ ‖a.p‖ + ‖Height.h N X‖ + ‖X‖ * |inner ℝ a.u N| := by
  have h := abs_real_inner_le_norm a.u (Height.h N X)
  rw [a.unit,one_mul] at h
  have e : a.station X = inner ℝ a.u (Height.h N X)+z N X*inner ℝ a.u N := by
    rw [horizontal,inner_sub_right,real_inner_smul_right,sub_add_cancel,Site.station]
  have b : |z N X| ≤ ‖X‖ := by
    rw [alt,real_inner_comm]
    exact Local.axis_bound u X
  have r := abs_add_le (inner ℝ a.u (Height.h N X)) (z N X*inner ℝ a.u N)
  rw [← e,abs_mul] at r
  have c := norm_add_le a.p (a.station X • a.u)
  rw [norm_smul,Real.norm_eq_abs,a.unit,mul_one] at c
  unfold Site.foot Site.atStation
  linarith only [h,c,r,mul_le_mul_of_nonneg_right b (abs_nonneg (inner ℝ a.u N))]

namespace Link
variable {w z : S.label} (t : Link S i j x y w z K η ε B)
include t

theorem localize (sm : H₀ K B*S.d i ≤ S.r i) (l) (hl : l ∈ i) :
    Localized (view S j) (S.X i) (S.L l) (S.d i) (S.r i) (C₀ K B) := by
  have pd := t.first.pose.pd
  have p := span_pos t.plan
  have u := t.last.pose.unit
  refine Grouping.localized (M:=span₀ K B) u (S.positive_r _ t.first.hit.mem)
    (t.first.pose.size _ hl) ?_ ?_ p.le
  · have a := norm_sub_le (S.X i-‖S.X i‖ • view S j) (S.Q i l)
    rw [sub_right_comm] at a
    have b := norm_sub_le (S.X i-S.Q i l-‖S.X i‖ • view S j)
      ((S.r i-‖S.X i‖) • view S j)
    rw [sub_smul,norm_sub_rev (S.r i • view S j) _,sub_sub_sub_cancel_right] at b
    change ‖S.X i-S.Q i l-S.r i • view S j‖ ≤ _
    have c := b
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,u,mul_one] at c
    unfold span₀ at p ⊢
    linarith only [a,c,t.vector_gap,t.first.pose.size l hl,radius_gap t.first.pose,pd,
      mul_pos p pd]
  · unfold H₀ C₀ at sm
    linarith only [sm,pd]

theorem away (step : gap K η B*S.d i ≤ S.d j) :
    c₀ η * S.d i ≤ ‖S.W (view S j) i‖ := by
  let a := B * speed K B
  have p := t.first.pose.pd
  have q := t.plan.pe
  have l := t.first.pose.length
  have r : 0 ≤ a := by
    have e := t.plan.pk
    have b := t.bp
    unfold a speed span
    positivity
  have v : S.d j * aim S j y ≤ (1+a) * mass S i := by
    apply le_of_sq_le_sq _ (mul_pos (by positivity) t.first.pose.ma).le
    rw [mul_pow (1+a)]
    exact t.other_square.trans (mul_le_mul_of_nonneg_right
      (show a ≤ (1+a)^2 by nlinarith only [r,sq_nonneg a]) (sq_nonneg _))
  have small : ‖S.X i‖ * aim S j y ≤ η/4*S.d i := by
    have s : 4*(1+a)*S.d i ≤ S.d j*η := by
      unfold gap at step
      rw [div_mul_eq_mul_div,div_le_iff₀ q] at step
      exact step
    have h := mul_le_mul_of_nonneg_left v l.le
    rw [mul_left_comm _ (1+a),t.first.pose.moment] at h
    apply le_of_mul_le_mul_left _ t.last.pose.pd
    linarith only [h,mul_le_mul_of_nonneg_right s p.le]
  have e := t.first.large
  have b := station_bound t.last.pose.unit (S.X i) (S.L y)
  change ‖S.Q i y‖ ≤ ‖(S.L y).p‖ + ‖S.W (view S j) i‖ + ‖S.X i‖ * aim S j y at b
  unfold c₀
  linarith only [e,b,small,t.first.base _ (.inr rfl),
    mul_le_mul_of_nonneg_right t.plan.thin p.le,mul_pos q p]
end Link

end
end Voronoi.Transverse
