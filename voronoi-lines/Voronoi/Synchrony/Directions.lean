import Voronoi.Synchrony.Weak
import Voronoi.Breadth.Begin

/-!
# A finite list of directions detects every displacement
-/

namespace Voronoi.Synchrony

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {m l₀' : ℕ}

structure Net (m : ℕ) where
  dir : Fin m → R3
  bound : ∀ i, ‖dir i‖ ≤ 1
  sees : ∀ v, ∃ i, ‖v‖ ≤ 2*inner ℝ (dir i) v

theorem net : ∃ m, Nonempty (Net m) := by
  obtain ⟨m,z,d,g⟩ := compass (by norm_num : (0:ℝ) < 1/2)
  let f (i : Fin m) := if ‖d i‖ ≤ 1 then d i else 0
  refine ⟨m,⟨⟨f,fun i => ?_,fun v => ?_⟩⟩⟩
  · unfold f
    split
    · assumption
    simp
  by_cases a : v = 0
  · exact ⟨z v,by simp [a]⟩
  have p := norm_pos_iff.mpr a
  let t := Frame.direction v
  obtain ⟨e,b⟩ := g t (Frame.dir_unit p)
  refine ⟨z t,?_⟩
  have h := (real_inner_le_norm (t-d (z t)) v).trans
    (mul_le_mul_of_nonneg_right b p.le)
  have w : inner ℝ t v = ‖v‖ := by
    conv => lhs; rhs; rw [Frame.dir_eq p]
    change inner ℝ t (‖v‖ • t) = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,show ‖t‖ = 1 from Frame.dir_unit p,
      one_pow,mul_one]
  rw [inner_sub_left,w] at h
  rw [show f (z t) = d (z t) from if_pos e.le]
  linarith only [h]

end
end Voronoi.Synchrony
