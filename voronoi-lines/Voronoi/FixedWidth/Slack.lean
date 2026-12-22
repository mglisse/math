import Voronoi.FixedWidth.Test

/-!
# A small transverse error at the two pinned contacts
-/

namespace Voronoi.FixedWidth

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
variable {e a : ℝ} {M₀ N₀ U₀ Z₀ F₀ V₀ : R3}

structure Match (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) (H e : ℝ) : Prop
    extends Large S i j x y H e where
  direction : ∃ v ∈ i, 1000000*‖Height.h (S.L v).u (S.Q j y-S.Q i x)‖ ≤ H

theorem Large.base (h : Large S i j x y H e) :
    1000000*inner ℝ (normal S i x) (S.Q j y-S.Q i x) ≤ H*‖normal S i x-normal S j y‖ := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ h.first)
  have s := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 1000000) (norm_nonneg _))
    h.small 2
  linarith only [s,h.cost,support h.first h.left j y,sq_nonneg ‖S.Q j y-S.Q i x‖]

theorem along (unit : ‖V₀‖ = 1) (cl : 1000000*‖Z₀‖ ≤ e)
    (tiny : 1000000*‖Height.h V₀ Z₀‖ ≤ H)
    (b : 1000000*e*|inner ℝ V₀ M₀| ≤ H*‖M₀-N₀‖)
    (g : e*|inner ℝ V₀ N₀| ≤ inner ℝ N₀ Z₀ + 5*(H*‖M₀-N₀‖))
    (base : 1000000*inner ℝ M₀ Z₀ ≤ H*‖M₀-N₀‖) :
    1000000*inner ℝ N₀ Z₀ ≤ 10*(H*‖M₀-N₀‖) := by
  have a := mul_le_mul_of_nonneg_right tiny (norm_nonneg (N₀-M₀))
  have p := mul_le_mul_of_nonneg_left (real_inner_le_norm (N₀-M₀) (Height.h V₀ Z₀))
    (by norm_num : (0:ℝ) ≤ 1000000)
  rw [norm_sub_rev N₀ M₀] at a p
  let t := Height.z V₀ Z₀
  have l : 1000000*|t| ≤ e :=
    (mul_le_mul_of_nonneg_left (Height.z_bound unit Z₀) (by norm_num : (0:ℝ) ≤ 1000000)).trans cl
  have c := mul_le_mul_of_nonneg_right l (abs_nonneg (inner ℝ V₀ (N₀-M₀)))
  have pe : 0 ≤ e := le_trans (by positivity) cl
  have d := mul_le_mul_of_nonneg_left
    (abs_sub (inner ℝ V₀ N₀) (inner ℝ V₀ M₀)) pe
  have eq := congrArg (inner ℝ (N₀-M₀)) (Height.split V₀ Z₀)
  rw [inner_add_right,real_inner_smul_right,real_inner_comm V₀,
    inner_sub_left _ _ Z₀] at eq
  have z := le_abs_self (t * inner ℝ V₀ (N₀-M₀))
  rw [abs_mul] at z
  change _ + t*inner ℝ V₀ (N₀-M₀) = _ at eq
  rw [inner_sub_right] at eq c z
  have pp := mul_nonneg pe (abs_nonneg (inner ℝ V₀ M₀))
  linarith only [pp,b,g,base,p,a,eq,c,d,z,mul_nonneg ((by positivity : 0 ≤
    1000000*‖Height.h V₀ Z₀‖).trans tiny) (norm_nonneg (M₀-N₀))]

namespace Match
variable (h : Match S i j x y H e)
include h

theorem slack :
    1000000*inner ℝ (normal S j y) (S.Q j y-S.Q i x) ≤ 10*(H*‖normal S i x-normal S j y‖) := by
  obtain ⟨v,a,b⟩ := h.direction
  exact along (S.L v).unit h.small b (h.toLarge.bearing a) (h.toLarge.test a) h.toLarge.base

theorem axis (a : u ∈ i) :
    e*|inner ℝ (S.L u).u (normal S j y)| ≤ 6*(H*‖normal S i x-normal S j y‖) := by
  linarith only [h.slack,h.toLarge.test a,h.toLarge.budget]

end Match

end
end Voronoi.FixedWidth
