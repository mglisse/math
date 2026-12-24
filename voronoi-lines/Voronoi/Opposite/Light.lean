import Voronoi.Opposite.Pay

/-!
# An obstruction using the direction gap of the returning pair
-/

namespace Voronoi.Opposite

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ShortPairs
variable {D₀ : S.label → Prop}

theorem Jump.impossible (b : Jump S i j x y) (p : Measurements S a t)
    (fast : 10000*a i*length S i x y ≤ Chords.slope S x y*S.d i) : False := by
  have g : Chords.slope S x y*angle S i j x ≤ 32*rate S i x y := by
    linarith only [b.gap,b.rates]
  have u := S.positive_r _ b.left.mem
  have v := S.positive_d _ b.left.mem
  have w := p.pa _ b.left.mem
  have pos : 0 < Chords.slope S x y := pos_of_mul_pos_left
    ((mul_pos (mul_pos (by norm_num) w) (length_pos b.left)).trans_le fast) v.le
  have d := congrArg (fun t => a i*S.d i*t) (rate_mul b.left)
  dsimp only at d
  linarith only [d,mul_le_mul_of_nonneg_left g (mul_pos u (mul_pos w v)).le,
    mul_le_mul_of_nonneg_right fast v.le,
    mul_le_mul_of_nonneg_left (b.far p) pos.le,
    mul_pos pos (sq_pos_of_pos v)]

/-- The gap times the length and the transverse width enter on equal
terms in the return test. The gap here uses consistently oriented lines. -/
def Covered (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (i : Finset S.label) (x y : S.label) :=
  1000000000000*a i*length S i x y^2 ≤
    S.d i*max ‖side S i x y‖ (Chords.slope S x y*length S i x y)

structure Visit (S : Sample R3 χ) (a : Finset S.label → ℝ) (K : ℝ)
    (O : R3) (i : Finset S.label) (x y : S.label) : Prop where
  hit : S.Hit i x y
  near : 100*‖S.Q i x-O‖ ≤ length S i x y
  short : 1000000000*K*length S i x y ≤ S.d i
  thin : 100*a i ≤ 1
  covered : Covered S a i x y

namespace Visit
variable (f : Visit S a K O i x y)
include f

theorem heavy (p : Setup S a t K)
    (slow : 100000000*Chords.slope S x y*length S i x y ≤ ‖side S i x y‖) :
    Pin S a K O i x y := by
  have r := length_pos f.hit
  have d := S.positive_d _ f.hit.mem
  have s := Chords.slope_nonneg S x y
  have c := f.covered
  unfold Covered at c
  rw [max_eq_left (by linarith only [slow,mul_nonneg s r.le])] at c
  let E := S.d i / (1000000*length S i x y)
  have e : E*(1000000*length S i x y) = S.d i :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) r).ne'
  have k : 1 ≤ E := by
    apply le_of_mul_le_mul_right _ (show 0 < 1000000*length S i x y by positivity)
    linarith only [e,f.short,mul_le_mul_of_nonneg_right p.big r.le,r]
  refine ⟨f.hit,f.near,f.short,f.thin,?_,E,k,by linarith only [e],?_⟩
  · rw [norm_sub_rev]
    exact slow
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 1000000*length S i x y by positivity))
  have b := congrArg (fun t => t^2*‖side S i x y‖) e
  dsimp only at b
  linarith only [b,mul_le_mul_of_nonneg_left c d.le]

end Visit

end
end Voronoi.Opposite
