import Voronoi.Transverse.Bearing
import Voronoi.Short.All

/-!
# Comparing two marks using a single small foot
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}

/-- A comparison allowing different bounds on the winning foot
and on the competitor's offset. All scales use the center distance. -/
theorem one_side (m : i ∈ S.M) (l : 0 < ‖S.X i‖) (hx : x ∈ i)
    (small : ‖S.Q i x‖ ≤ R*‖S.X i‖) (off : ‖(S.L y).p‖ ≤ B*‖S.X i‖) :
    2*inner ℝ ((S.L y).p-(S.L x).p) (view S i) + ‖S.X i‖*(aim S i y)^2 ≤
      (R^2+B^2)*‖S.X i‖ := by
  have dot (A : R3) : ‖S.X i‖ * inner ℝ A (view S i) = inner ℝ A (S.X i) := by
    rw [← real_inner_smul_right,view,← Frame.dir_eq l]
  have station : ‖S.X i‖ * aim S i y = |(S.L y).station (S.X i)| := by
    rw [aim,Site.station,← dot,abs_mul,abs_of_pos l]
  have t := (S.s.mark i m).wins.win hx y
  unfold Site.score at t
  have p := pow_le_pow_left₀ (abs_nonneg _) (((S.L x).sizes (S.X i)).2.trans small) 2
  rw [sq_abs] at p
  apply le_of_mul_le_mul_left _ l
  rw [mul_add,mul_left_comm,dot,inner_sub_left,← mul_assoc ‖S.X i‖ ‖S.X i‖,← sq,
    ← mul_pow,station,sq_abs]
  linarith only [t,p,pow_le_pow_left₀ (norm_nonneg _) off 2,sq_nonneg ‖(S.L x).p‖]

structure Sight (S : Sample R3 χ) (i j : Finset S.label) (y : S.label) (K R : ℝ) : Prop where
  left : Pose S i
  right : j ∈ S.M
  length : 0 < ‖S.X j‖
  mem : y ∈ j
  cap : ‖view S i-view S j‖ ≤ 1
  order : ‖S.X i‖ ≤ K*‖S.X j‖
  origin : ‖(S.L y).p‖ ≤ R*‖S.X i‖
  small : ‖S.Q j y‖ ≤ R*‖S.X j‖
  near : 201*S.d i ≤ R*‖S.X i‖

namespace Sight
variable (h : Sight S i j y K R)
include h

theorem pr : 0 < R :=
  pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos (by norm_num) h.left.pd) h.near)
    h.left.length.le

theorem projection (hx : x ∈ i) : aim S i x ≤ R := by
  apply le_of_mul_le_mul_left _ h.left.length
  rw [h.left.station,mul_comm _ R]
  exact ((S.L x).sizes _).2.trans ((h.left.size x hx).trans h.near)

theorem power (hx : x ∈ i) :
    (aim S j x)^2 ≤ (1+K)^2 * R^2 + 4*K*R*‖view S i-view S j‖ := by
  have size := (h.left.size x hx).trans h.near
  have px := ((S.L x).sizes (S.X i)).1.trans size
  have py : ‖(S.L x).p‖ ≤ K*R*‖S.X j‖ := by
    linarith only [px,mul_le_mul_of_nonneg_left h.order h.pr.le]
  have u := one_side h.left.mem h.left.length hx size h.origin
  have v := one_side h.right h.length h.mem h.small py
  have a := drift _ _ (view S i) (view S j) px h.origin
  rw [← neg_sub,inner_neg_left] at u
  apply le_of_mul_le_mul_left _ h.length
  linarith only [u,v,a,mul_nonneg h.left.length.le (sq_nonneg (aim S i y)),
    mul_le_mul_of_nonneg_left h.order (sq_nonneg R),
    mul_le_mul_of_nonneg_left h.order (mul_nonneg h.pr.le (norm_nonneg (view S i-view S j)))]
end Sight

def Turn (S : Sample R3 χ) (i : Finset S.label) (A : ℝ) :=
  ∃ x ∈ i, ∃ y ∈ i, Across A (S.L x).u (S.L y).u

def multiple (K A : ℝ) := 1 + (1+K)^2 + 16*K*A
def reach (K A : ℝ) := A*(2+2*multiple K A)

theorem reach_pos (hk : 0 < K) (ha : 0 < A) : 0 < reach K A := by
  unfold reach multiple
  positivity

theorem limit_size (hk : 0 < K) (ha : 0 < A) (pr : 0 < R)
    (bound : B^2 ≤ (1+K)^2 * R^2 + 4*K*R*(A*(2*R+2*B))) :
    B ≤ multiple K A*R := by
  rcases le_total B R with t|t
  · exact t.trans (le_mul_of_one_le_left pr.le (by
      unfold multiple
      linarith only [sq_nonneg (1+K),mul_pos hk ha]))
  apply le_of_mul_le_mul_left _ (pr.trans_le t)
  unfold multiple
  have v := mul_le_mul_of_nonneg_right t pr.le
  linarith only [bound,mul_le_mul_of_nonneg_left v (sq_nonneg (1+K)),
    mul_le_mul_of_nonneg_left v (mul_pos hk ha).le,mul_pos (pr.trans_le t) pr]

theorem Sight.angle (h : Sight S i j y K R) (turn : Turn S i A)
    (hk : 0 < K) (ha : 0 < A) : ‖view S i-view S j‖ ≤ reach K A*R := by
  obtain ⟨u,hu,v,hv,f⟩ := turn
  let Z := max (aim S j u) (aim S j v)
  have ub : ‖view S i-view S j‖ ≤ A*(2*R+2*Z) := by
    refine (f _ _ h.left.unit (Frame.dir_unit h.length) h.cap).trans (mul_le_mul_of_nonneg_left ?_ ha.le)
    change aim S i u+aim S i v+aim S j u+aim S j v ≤ _
    unfold Z
    linarith only [h.projection hu,h.projection hv,
      le_max_left (aim S j u) (aim S j v),le_max_right (aim S j u) (aim S j v)]
  have t : Z^2 ≤ (1+K)^2 * R^2 + 4*K*R*‖view S i-view S j‖ := by
    rcases max_choice (aim S j u) (aim S j v) with e|e
    · exact (congrArg (fun t => t^2) e).le.trans (h.power hu)
    · exact (congrArg (fun t => t^2) e).le.trans (h.power hv)
  have pos := h.pr
  have g : Z ≤ multiple K A*R := limit_size hk ha pos
    (t.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ub (by positivity))))
  unfold reach
  linarith only [ub,mul_le_mul_of_nonneg_left g ha.le]

end
end Voronoi.Nearby
