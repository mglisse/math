import Voronoi.ForwardFeet.Change

/-!
# The difference of the squared foot displacements
-/

namespace Voronoi.ForwardFeet

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

variable (q : Valid T V E L K)
include q

/-- The sum of the two initial normals is perpendicular to the chord. -/
theorem cancel (m : e ∈ E) (a : Bool) :
    inner ℝ (T.N e a) (T.Q e (!a)-T.Q e a) +
    inner ℝ (T.N e (!a)) (T.Q e (!a)-T.Q e a) = 0 := by
  have v := q.direct m a
  have x := chord_alt v
  have y := chord_alt v.symm
  rw [← neg_sub (S.Q _ (T.label e (!a))),inner_neg_right,norm_neg] at y
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ) < 2) (S.positive_r _ v.mem)).ne'
  unfold Table.N Table.Q
  linarith only [x,y]

theorem power_diff (m : e ∈ E) (i : Fin n) (a : Bool) :
    ‖T.U e i a‖^2 - ‖T.U e i (!a)‖^2 =
      inner ℝ (T.M e i a+T.M e i (!a)) (T.Q e (!a)-T.Q e a) := by
  have v := congrArg (fun t => (S.r (T.X i e)-S.r (T.C e))*t) (cancel q m a)
  dsimp only [Table.Q,Table.N] at v
  unfold Table.U Table.Q Table.M move
  rw [← support_both (q.direct m a) (q.visit m i a),inner_add_left]
  simp only [inner_sub_left,real_inner_smul_left]
  linarith only [v]

theorem cost (m : e ∈ E) (i : Fin n) (a o : Bool) :
    ‖T.U e i o‖^2 - ‖T.U e i a‖^2 ≤ 18*T.t e i false*T.D e := by
  by_cases d : a = o
  · rw [d,sub_self]
    exact mul_nonneg (mul_nonneg (by norm_num) (q.pos _ m _ _).le) (q.chord m).le
  have t : a = !o := by cases a <;> cases o <;> simp_all
  rw [t,power_diff q m i o]
  refine (real_inner_le_norm _ _).trans ?_
  rw [chord]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (by change T.t _ _ _ + T.t _ _ _ ≤ 18*T.t _ _ _; linarith only [q.same m i o false,q.same m i (!o) false])) (q.chord m).le

end
end Voronoi.ForwardFeet
