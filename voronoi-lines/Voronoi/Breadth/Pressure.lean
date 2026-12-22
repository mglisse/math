import Voronoi.Breadth.Settings

/-!
# Pressure from a chord on another sphere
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

/-- T is the far contact, Q the nearby contact, and Z a contact
of a competing sphere. All positions are in the same coordinates. -/
private theorem two_spheres (p : 0 < ρ) (r₀ : ρ ≤ 2*r) (q : 0 < R)
    (b : 0 < d) (low : ‖Z-Q‖ ≤ d) (high : ‖T-Z‖ ≤ 2*D)
    (d₀ : 100*c*D ≤ d) (pc : 0 < c) (pd : 0 < D)
    (eq : 2*ρ*inner ℝ U (T-Q) = d^2)
    (xz : 2*ρ*inner ℝ U (Z-Q) ≤ ‖Z-Q‖^2)
    (yt : 2*R*inner ℝ O (T-Z) ≤ ‖T-Z‖^2) :
    d^2 ≤ ‖Z-Q‖^2 + 4*r*(inner ℝ (U-O) (T-Z) + d*(D/(c*R))) := by
  have cap : inner ℝ O (T-Z) ≤ d*(D/(c*R)) := by
    rw [← mul_div_assoc,le_div_iff₀ (mul_pos pc q)]
    linarith only [mul_le_mul_of_nonneg_left yt pc.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) high 2) pc.le,
      mul_le_mul_of_nonneg_right d₀ pd.le,mul_pos b pd]
  have u : d^2 ≤ ‖Z-Q‖^2 + 2*ρ*(inner ℝ (U-O) (T-Z) + d*(D/(c*R))) := by
    rw [inner_sub_left,show T-Z = T-Q-(Z-Q) by abel,inner_sub_right]
    rw [show T-Q-(Z-Q) = T-Z by abel]
    linarith only [eq,xz,mul_le_mul_of_nonneg_left cap p.le]
  have z : 0 ≤ inner ℝ (U-O) (T-Z) + d*(D/(c*R)) := by
    apply nonneg_of_mul_nonneg_right _ p
    linarith only [u,pow_le_pow_left₀ (norm_nonneg _) low 2]
  linarith only [u,mul_le_mul_of_nonneg_right r₀ z]

private theorem replace_normal (p : 0 < r) (pd : 0 < D)
    (high : ‖T-Z‖ ≤ 2*D) (n : r*‖N-U‖ ≤ η*D)
    (e : T-Q = d • V) (w : ‖Z-Q‖ ≤ c*d) :
    r*inner ℝ (U-O) (T-Z) ≤ r*d*(inner ℝ V (N-O) + c*‖N-O‖) + 2*η*D^2 := by
  have f := (real_inner_le_norm (U-N) (T-Z)).trans
    (mul_le_mul_of_nonneg_left high (norm_nonneg _))
  rw [norm_sub_rev U] at f
  have g : inner ℝ (N-O) (Q-Z) ≤ ‖N-O‖*(c*d) := by
    apply le_trans (real_inner_le_norm _ _)
    rw [norm_sub_rev Q]
    exact mul_le_mul_of_nonneg_left w (norm_nonneg _)
  have z : inner ℝ (U-O) (T-Z) = inner ℝ (U-N) (T-Z) +
      (d*inner ℝ V (N-O) + inner ℝ (N-O) (Q-Z)) := by
    rw [← real_inner_smul_left,← e,real_inner_comm (N-O) (T-Q),← inner_add_right,sub_add_sub_cancel,
      ← inner_add_left,sub_add_sub_cancel]
  linarith only [mul_le_mul_of_nonneg_left g p.le,mul_le_mul_of_nonneg_left f p.le,
    mul_le_mul_of_nonneg_right n pd.le,congrArg (fun t => r*t) z]

theorem pressure (p : Setup c ε η J) (pd : 0 < D) (pr : 0 < r)
    (u : 0 < ρ) (r₀ : ρ ≤ 2*r) (q : 0 < R)
    (h : ‖Z-Q‖ ≤ 3*ε*D) (n : r*‖N-U‖ ≤ η*D)
    (d₀ : 100*c*D ≤ ‖T-Q‖) (d₁ : ‖T-Q‖ ≤ D) (e : T-Q = ‖T-Q‖ • V)
    (eq : 2*ρ*inner ℝ U (T-Q) = ‖T-Q‖^2)
    (xz : 2*ρ*inner ℝ U (Z-Q) ≤ ‖Z-Q‖^2)
    (yt : 2*R*inner ℝ O (T-Z) ≤ ‖T-Z‖^2) :
    Force c D r R N O V := by
  have pc := p.pos
  have b := lt_of_lt_of_le (by positivity : 0 < 100*c*D) d₀
  have w : ‖Z-Q‖ ≤ c*‖T-Q‖ := by
    linarith only [h,mul_le_mul_of_nonneg_left d₀ pc.le,
      mul_le_mul_of_nonneg_right p.eps pd.le,mul_pos p.pe pd]
  have low : 100*‖Z-Q‖ ≤ ‖T-Q‖ := by
    linarith only [w,mul_le_mul_of_nonneg_right p.tiny b.le,b]
  have high : ‖T-Z‖ ≤ 2*D := by
    linarith only [low,d₁,b,norm_sub_le_norm_sub_add_norm_sub T Q Z,norm_sub_rev Q Z]
  have a := two_spheres u r₀ q b (by linarith only [low,b]) high d₀ pc pd eq xz yt
  have f := replace_normal (O:=O) pr pd high n e w
  have m : 10000*η*D^2 ≤ ‖T-Q‖^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) d₀ 2,
      mul_le_mul_of_nonneg_right (p.eh.trans p.eps) (sq_nonneg D)]
  unfold Force
  apply le_of_mul_le_mul_left _ (mul_pos pr b)
  rw [show r*‖T-Q‖*(c*(D/r)) = ‖T-Q‖*c*D by field_simp]
  linarith only [a,f,m,mul_le_mul_of_nonneg_right d₀ b.le,
    pow_le_pow_left₀ (by positivity) low 2,sq_nonneg ‖T-Q‖]

end
end Voronoi.Breadth
