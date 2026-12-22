import Voronoi.Breadth.Witness

/-!
# A large increase in radius forces motion in the positive direction
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}

def Rising (c D r : ℝ) (N O V : R3) :=
  c*D ≤ 4*r*‖N-O‖ ∧ -(2*c*‖N-O‖) ≤ inner ℝ V (N-O)

theorem Force.allow (p : Setup c ε η J) (a : Force c D r R N O V)
    (pd : 0 < D) (pr : 0 < r) (q : 0 < R)
    (low : D ≤ c*c*R*‖N-O‖) :
    -(2*c*‖N-O‖) ≤ inner ℝ V (N-O) := by
  have t : D/(c*R) ≤ c*‖N-O‖ := by
    rw [div_le_iff₀ (mul_pos p.pos q)]
    linarith only [low]
  unfold Force at a
  linarith only [a,t,mul_pos p.pos (div_pos pd pr)]

theorem Force.rise (p : Setup c ε η J) (a : Force c D r R N O V) (v : ‖V‖ = 1)
    (pd : 0 < D) (pr : 0 < r) (q : 0 < R) (high : J*r ≤ R) :
    Rising c D r N O V := by
  have b : 2*r ≤ c*c*R := by
    linarith only [mul_le_mul_of_nonneg_right p.band pr.le,pr,
      mul_le_mul_of_nonneg_left high (mul_pos p.pos p.pos).le]
  have z : D/(c*R) ≤ c*(D/r)/2 := by
    rw [← mul_div_assoc,div_div,div_le_div_iff₀ (mul_pos p.pos q)
      (mul_pos pr (by norm_num))]
    linarith only [mul_le_mul_of_nonneg_right b pd.le]
  have t := real_inner_le_norm V (N-O)
  rw [v,one_mul] at t
  unfold Force at a
  have h : c*(D/r) ≤ 4*‖N-O‖ := by
    linarith only [a,t,z,mul_le_mul_of_nonneg_right p.cap (norm_nonneg (N-O))]
  refine ⟨?_,?_⟩
  case refine_2 =>
    linarith only [a,z,mul_pos p.pos (div_pos pd pr),mul_nonneg p.pos.le (norm_nonneg (N-O))]
  rw [← mul_div_assoc,div_le_iff₀ pr] at h
  linarith only [h]

theorem Force.same (p : Setup c ε η J) (a : Force c D r R N O V)
    (pd : 0 < D) (pr : 0 < r) (q : 0 < R)
    (b : r ≤ 2*R) (high : J*D ≤ r*‖N-O‖) :
    Rising c D r N O V := by
  have low : 100*D ≤ 2*(c*c*R*‖N-O‖) := by
    linarith only [mul_le_mul_of_nonneg_right p.band pd.le,
      mul_le_mul_of_nonneg_left high (mul_pos p.pos p.pos).le,
      mul_le_mul_of_nonneg_right b (mul_nonneg (mul_pos p.pos p.pos).le (norm_nonneg (N-O)))]
  exact ⟨by linarith only [high,mul_le_mul_of_nonneg_right p.high pd.le,
    mul_le_mul_of_nonneg_right p.cap pd.le,pd],a.allow p pd pr q (by linarith only [low,pd])⟩

theorem Setup.speed (p : Setup c ε η J) (pd : 0 < D) (v : 0 ≤ a)
    (b : r ≤ 2*R) (low : c*D ≤ 4*r*a) :
    2*ε*D ≤ r*a ∧ 100*(2*ε*D) ≤ c*c*R*a := by
  have u := mul_le_mul_of_nonneg_right p.small pd.le
  have l := mul_le_mul_of_nonneg_left low (mul_pos p.pos p.pos).le
  have m := mul_le_mul_of_nonneg_right b (mul_nonneg (mul_pos p.pos p.pos).le v)
  constructor
  · linarith only [low,u,mul_le_mul_of_nonneg_right (p.cube.trans p.sq) pd.le,mul_pos p.pe pd]
  linarith only [u,l,m,mul_pos p.pe pd]

theorem Useful.turn (p : Setup c ε η J)
    (m : i ∈ S.M) (mx : x ∈ i) (n : j ∈ S.M) (my : y ∈ j)
    (pd : 0 < D) (f : Useful S c ε D i x V)
    (cap : ‖normal S i x-normal S j y‖ ≤ c)
    (close : ‖S.Q j y-S.Q i x‖ ≤ 2*ε*D)
    (b : S.r i ≤ 2*S.r j)
    (a : Rising c D (S.r i) (normal S i x) (normal S j y) V) :
    30*c*‖normal S i x-normal S j y‖ ≤ inner ℝ V (normal S i x-normal S j y) := by
  have h := p.speed pd (norm_nonneg _) b a.1
  have e := along m mx n my p.pos p.cap (close.trans h.1)
    ((mul_le_mul_of_nonneg_left close (by norm_num)).trans h.2)
  have w := detect (S.L x).unit f.unit (norm_normal m mx) (norm_normal n my)
    f.across (normal_orth _ _ _) f.tilt p.cap cap e
  have z := mul_nonneg p.pos.le (norm_nonneg (normal S i x-normal S j y))
  rcases le_abs.mp w with l|l
  · exact l
  linarith only [l,a.2,z]

end
end Voronoi.Breadth
