import Voronoi.Travel.Sign

/-!
# A signed bound from the support inequality at one translated point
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

theorem signed_shift (p : 0 < d) (big : 64*d ≤ A) (slope : A ≤ 4*|b|)
    (range : 64*σ^2*|s| ≤ A)
    (test : 2*s*b + b^2/2 ≤ A^2/512 + 4*d^2 + 4*σ^2*s^2) :
    s*b < 0 ∧ A ≤ 32*|s| := by
  have a : 0 < A := by linarith only [big,p]
  have up : A^2 ≤ 16*b^2 := by
    have e := pow_le_pow_left₀ a.le slope 2
    rw [mul_pow,sq_abs] at e
    linarith only [e]
  have low := pow_le_pow_left₀ (show 0 ≤ 64*d by positivity) big 2
  have w := mul_le_mul_of_nonneg_right range (abs_nonneg s)
  rw [mul_assoc, ← sq, sq_abs] at w
  have g : 2*s*b + b^2/3 < A*|s|/16 := by
    linarith only [test,low,up,w,sq_pos_of_pos a]
  have z := mul_le_mul_of_nonneg_right slope (abs_nonneg s)
  have t : A*|s| ≤ 4*|s*b| := by rw [abs_mul]; linarith only [z]
  have neg : s*b < 0 := by
    by_contra! h
    rw [abs_of_nonneg h] at t
    linarith only [t,h,g,sq_nonneg b]
  rw [abs_of_neg neg] at t
  refine ⟨neg,?_⟩
  have h : b^2 ≤ 8*|s| *|b| := by
    have q := abs_mul s b
    rw [abs_of_neg neg] at q
    linarith only [q,t,g,neg]
  have v := le_of_mul_le_mul_right (show |b| *|b| ≤ 8*|s| *|b| by
    rw [← sq,sq_abs]; exact h) (show 0 < |b| by linarith only [a,slope])
  linarith only [slope,v]

theorem norm_shift (u : ‖V₀‖ = 1) (bound : ‖W₀‖ ≤ d + |s| *σ) (b : ℝ) :
    ‖W₀ + (b/2) • V₀‖^2 ≤ 4*d^2 + 4*σ^2*s^2 + b^2/2 := by
  have v := norm_add_le W₀ ((b/2) • V₀)
  rw [norm_smul,u,mul_one,Real.norm_eq_abs] at v
  have t := pow_le_pow_left₀ (norm_nonneg _) v 2
  have q := pow_le_pow_left₀ (norm_nonneg _) bound 2
  have m := sq_nonneg (‖W₀‖-|b/2|)
  have l := sq_nonneg (d-|s| *σ)
  have e : (|b/2|)^2 = (b/2)^2 := sq_abs _
  have f : (|s| *σ)^2 = s^2*σ^2 := by rw [mul_pow,sq_abs]
  linarith only [t,q,m,l,e,f]

end
end Voronoi.Flight
