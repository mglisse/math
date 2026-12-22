import Voronoi.ContactOrder.Far

/-!
# The radial change measures the component along the chord
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

namespace Far
variable (u : Far P H L η)
include u

theorem precision (h : e ∈ H) (k) (a) :
    |2 * inner ℝ (P.V e k a) (P.chordDir e a) +
      (P.r1 e k-P.r0 e)*(P.D e/P.r0 e)| ≤ 10*η*‖P.V e k a‖ := by
  rw [abs_le]
  refine ⟨?_,u.inequality h h (a:=a) rfl k⟩
  have eq := support_move ((u.core _ h).direct a) ((u.outer _ h k).direct a)
  change 2*inner ℝ (P.V e k a) (P.Q e (!a)-P.Q e a)+
    ((P.r1 e k-P.r0 e)/P.r0 e)*‖P.Q e (!a)-P.Q e a‖^2 =
    ‖S.Q (P.next e k) (site e a)-P.Q e a‖^2 -
    ‖S.Q (P.next e k) (site e (!a))-P.Q e (!a)‖^2 at eq
  rw [P.D_eq,u.chord_eq h a,real_inner_smul_right] at eq
  have d := u.bound h k (!a)
  have f := mul_le_mul (d.trans (u.reach h h k (!a))) (d.trans (u.same_edge h k a))
    (norm_nonneg _) (mul_nonneg u.good.le (u.positive h).le)
  apply le_of_mul_le_mul_right _ (u.positive h)
  simp only [div_eq_mul_inv] at eq ⊢
  linarith only [eq,f,sq_nonneg ‖S.Q (P.next e k) (site e a)-P.Q e a‖,
    mul_nonneg (mul_nonneg u.good.le (norm_nonneg (P.V e k a))) (u.positive h).le]

theorem extension (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w)
    (diff : P.D w ≤ η * P.D e) (k) :
    (P.r1 w k-P.r0 w)*P.D w ≤ 38*η*‖P.V w k a‖ := by
  have t := abs_real_inner_le_norm (P.V w k a) (P.chordDir e a)
  rw [u.unit_chord h,mul_one] at t
  have l : (P.r1 w k-P.r0 e)*P.D e ≤ 24*‖P.V w k a‖ := by
    have d := u.inequality h g p k
    rw [← mul_div_assoc] at d
    have x : (P.r1 w k-P.r0 e)*P.D e/P.r0 e ≤ 12*‖P.V w k a‖ := by
      linarith only [d,(abs_le.mp t).1,mul_le_mul_of_nonneg_right u.small (norm_nonneg (P.V w k a))]
    linarith only [(div_le_iff₀ (u.pos h)).mp x,
      mul_le_mul_of_nonneg_left (u.start h).2 (norm_nonneg (P.V w k a))]
  have z : (P.r1 w k-P.r0 e)*P.D w ≤ 24*η*‖P.V w k a‖ := by
    apply le_of_mul_le_mul_right _ (u.positive h)
    linarith only [mul_le_mul_of_nonneg_right l (u.positive g).le,
      mul_le_mul_of_nonneg_left diff (norm_nonneg (P.V w k a))]
  linarith only [z,u.core_gap g h p.symm,u.tiny g k a]

theorem behind (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w)
    (diff : P.D w ≤ η * P.D e) (k) :
    -24*η ≤ inner ℝ (P.ray w k a) (P.chordDir w a) := by
  have l : (P.r1 w k-P.r0 w)*(P.D w/P.r0 w) ≤ 38*η*‖P.V w k a‖ := by
    rw [← mul_div_assoc,div_le_iff₀ (u.pos g)]
    exact (u.extension h g p diff k).trans
      (le_mul_of_one_le_right (by have := u.good; positivity) (u.start g).1)
  have t := (abs_le.mp (u.precision g k a)).1
  conv at t => rhs; lhs; rhs; lhs; rw [u.ray_eq g k a]
  rw [real_inner_smul_left] at t
  apply le_of_mul_le_mul_left _ (u.cost g k a)
  linarith only [t,l]

theorem ahead (h : e ∈ H) (g : w ∈ H) (p : side a e = side a w)
    (diff : P.D w ≤ η * P.D e) (k) :
    inner ℝ (P.ray e k a) (P.chordDir w a) ≤ 22*η := by
  have t := u.inequality g h p.symm k
  have d : (P.r0 e-P.r1 e k)*P.D w ≤ 20*η*‖P.V e k a‖ := by
    have r := mul_le_mul_of_nonneg_left diff (abs_nonneg (P.r1 e k-P.r0 e))
    have l := mul_le_mul_of_nonneg_right (neg_le_abs (P.r1 e k-P.r0 e)) (u.positive g).le
    linarith only [l,r,mul_le_mul_of_nonneg_left (u.radius_gap h k a) u.good.le]
  have z : (P.r0 w-P.r1 e k)*P.D w ≤ 34*η*‖P.V e k a‖ := by
    have sm : P.D w ≤ P.D e := diff.trans (mul_le_of_le_one_left (u.positive h).le u.small)
    have t : (P.r0 w-P.r0 e)*P.D w ≤ 14*P.A.core := by
      apply le_of_mul_le_mul_right _ (u.positive h)
      linarith only [mul_le_mul_of_nonneg_right (u.core_gap h g p) (u.positive g).le,
        mul_le_mul_of_nonneg_left sm P.A.core_pos.le]
    linarith only [d,t,u.tiny h k a]
  have l : (P.r0 w-P.r1 e k)*(P.D w/P.r0 w) ≤ 34*η*‖P.V e k a‖ := by
    rw [← mul_div_assoc,div_le_iff₀ (u.pos g)]
    exact z.trans (le_mul_of_one_le_right (by have := u.good; positivity) (u.start g).1)
  conv at t => lhs; lhs; rhs; lhs; rw [u.ray_eq h k a]
  rw [real_inner_smul_left] at t
  apply le_of_mul_le_mul_left _ (u.cost h k a)
  linarith only [t,l]

end Far
end
end Voronoi.ContactOrder
