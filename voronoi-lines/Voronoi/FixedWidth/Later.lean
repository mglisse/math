import Voronoi.FixedWidth.Setup

/-!
# A later occurrence bounds the transverse error at an earlier contact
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

variable {a t : Finset S.label → ℝ}

/-- Only the later mark j needs a width estimate. The two contact
positions on x can come from balls of unrelated radii. -/
theorem later (v : Paths.Measurements S a t) (n : Paths.Near S a) (m : j ∈ S.M)
    (hx : x ∈ j) (hy : y ∈ j) (s : ‖S.Q i x-S.Q j x‖ ≤ S.d j) :
    ‖(S.L y).residual (S.Q i x)‖ ≤ 9*(a j*S.d j) := by
  let U := (S.L x).u
  let V := (S.L y).u
  have unit : ‖V‖ = 1 := (S.L y).unit
  have z : Height.h V V = 0 := by
    rw [Height.horizontal,Height.alt,real_inner_self_eq_norm_sq,unit,one_pow,one_smul,sub_self]
  have k : ‖Height.h V U‖ ≤ 8*a j := by
    have r := Height.h_bound unit (U-V)
    rw [map_sub,z,sub_zero] at r
    exact r.trans (n _ m _ hx _ hy)
  have f : ‖Height.h V (S.Q i x-S.Q j x)‖ ≤ S.d j*(8*a j) := by
    rw [Travel.travel,map_smul,norm_smul,Real.norm_eq_abs,← Travel.length]
    exact mul_le_mul s k (norm_nonneg _) (S.positive_d _ m).le
  rw [← Bundle.residual (S.L y) (S.X j)]
  change ‖Height.h V (S.Q i x-S.Q j y)‖ ≤ _
  rw [← sub_add_sub_cancel (S.Q i x) (S.Q j x) (S.Q j y),map_add]
  have g : ‖Height.h V (S.Q j x-S.Q j y)‖ ≤ a j*S.d j := v.across m hy hx
  exact (norm_add_le ..).trans ((add_le_add f g).trans_eq (by ring))

end
end Voronoi.FixedWidth
