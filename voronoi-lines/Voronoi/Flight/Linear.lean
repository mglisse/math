import Voronoi.Flight.Shift

/-!
# The station shift can be linear in the ratio of radii
-/

namespace Voronoi.Flight

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Travel
variable {H₀ h ℓ α β γ : ℝ}

namespace Jump
variable (g : Jump S i j x y D A)
include g

theorem stability :
    16*|inner ℝ (S.L y).u (S.Q i y-S.Q i x)-S.r i*inner ℝ (S.L y).u (normal S j x)| ≤
      D := by
  have b := abs_real_inner_le_norm ((S.L y).u-(S.L x).u) (normal S i x-normal S j x)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,normal_orth,normal_orth,sub_self,sub_zero] at b
  rw [← Travel.tangent g.start,← mul_sub,abs_mul,abs_of_pos (S.positive_r _ g.start)]
  linarith only [g.tilt,mul_le_mul_of_nonneg_left b (S.positive_r _ g.start).le]

theorem slope : A ≤ 4*|drift S j x y| := by
  let a := inner ℝ (S.L y).u (S.Q i y-S.Q i x)
  let b := inner ℝ (S.L y).u (normal S j x)
  have f : D ≤ 4*(S.r i*|b|) := by
    have e := abs_sub_abs_le_abs_sub a (S.r i*b)
    rw [abs_mul,abs_of_pos (S.positive_r _ g.start)] at e
    dsimp only [a,b] at e ⊢
    linarith only [g.along,g.stability,e,g.pos]
  apply le_of_mul_le_mul_right _ (S.positive_r _ g.start)
  rw [g.scale,drift,abs_mul,abs_of_pos (S.positive_r _ g.finish)]
  dsimp only [b] at f
  linarith only [mul_le_mul_of_nonneg_left f (S.positive_r _ g.finish).le]

theorem sign {o : Bool}
    (b : orient o (inner ℝ (S.L y).u (S.Q i y-S.Q i x)) ≤ 0) :
    orient o (drift S j x y) < 0 := by
  have z := g.stability
  have p := g.pos
  have v := g.along
  obtain ⟨l,u⟩ := abs_le.mp (show
      |inner ℝ (S.L y).u (S.Q i y-S.Q i x)-S.r i*inner ℝ (S.L y).u (normal S j x)| ≤
      D/16 by linarith only [z])
  have r := S.positive_r _ g.start
  cases o
  · change - _ ≤ 0 at b
    rw [abs_of_nonneg (by linarith only [b] :
      0 ≤ inner ℝ (S.L y).u (S.Q i y-S.Q i x))] at v
    exact neg_neg_of_pos (mul_pos (S.positive_r _ g.finish)
      (pos_of_mul_pos_right (by linarith only [p,v,u] : 0 < S.r i*inner ℝ (S.L y).u
        (normal S j x)) r.le))
  change inner ℝ (S.L y).u (S.Q i y-S.Q i x) ≤ 0 at b
  rw [abs_of_nonpos b] at v
  exact mul_neg_of_pos_of_neg (S.positive_r _ g.finish)
    (neg_of_mul_neg_right (by linarith only [p,v,l] :
      S.r i*inner ℝ (S.L y).u (normal S j x) < 0) r.le)

theorem signed {o : Bool}
    (b : orient o (inner ℝ (S.L y).u (S.Q i y-S.Q i x)) ≤ 0)
    (s : 64*‖(S.L y).u-(S.L x).u‖^2 * |step S i j x| ≤ A) :
    A ≤ 32*orient o (step S i j x) := by
  obtain ⟨a,t⟩ := signed_shift g.chord_pos g.large g.slope s g.test
  have e := g.sign b
  cases o
  · change -drift S j x y < 0 at e
    have v := neg_of_mul_neg_left a (by linarith only [e])
    rwa [abs_of_neg v] at t
  change drift S j x y < 0 at e
  have v : 0 < step S i j x := lt_of_not_ge (fun c =>
    (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos c e.le)) a)
  rwa [abs_of_pos v] at t

/-- Without a range restriction, only the magnitude is asserted. -/
theorem magnitude : A ≤ 32*‖S.Q j x-S.Q i x‖ ∨
    A < 64*‖(S.L y).u-(S.L x).u‖^2 * ‖S.Q j x-S.Q i x‖ := by
  rw [Travel.length]
  rcases le_or_gt (64*‖(S.L y).u-(S.L x).u‖^2 * |step S i j x|) A with h|h
  · exact Or.inl (signed_shift g.chord_pos g.large g.slope h g.test).2
  exact Or.inr h

theorem distance (v : ‖(S.L y).u-(S.L x).u‖ ≤ 1/2) :
    A ≤ 32*‖S.Q j x-S.Q i x‖ := by
  rcases g.magnitude with h|h
  · exact h
  have b := pow_le_pow_left₀ (norm_nonneg _) v 2
  linarith only [h,mul_le_mul_of_nonneg_right b (norm_nonneg (S.Q j x-S.Q i x)),
    norm_nonneg (S.Q j x-S.Q i x)]

end Jump

end
end Voronoi.Flight
