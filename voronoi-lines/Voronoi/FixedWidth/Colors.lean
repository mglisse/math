import Voronoi.FixedWidth.End
import Voronoi.Paths.Plan

/-!
# Rounding the displacement from each possible shared line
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
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

/-- Record one transverse vector for each of the at most four roles.
The same shared line has the same role at both marks. -/
theorem colors (pe : 0 < ε) :
    ∃ n, ∀ (S : Sample R3 χ) (H : ℝ), 0 < H →
      (∀ i ∈ S.M, ∀ u ∈ i, ∀ x ∈ i, ‖(S.L u).residual (S.Q i x)‖ ≤ 2*H) →
      ∃ tag : Keys S n, ∀ i ∈ S.M, ∀ x ∈ i, ∀ j ∈ S.M, ∀ y ∈ j, ∀ u ∈ i, u ∈ j →
        tag i x = tag j y →
        ‖Height.h (S.L u).u (S.Q j y-S.Q i x)‖ ≤ ε/100*H := by
  obtain ⟨m,c,w⟩ := mesh R3 2 (by positivity : 0 < ε/100)
  let code := Fintype.equivFin (Fin 4 → Fin m)
  refine ⟨Fintype.card (Fin 4 → Fin m),?_⟩
  intro S H ph width
  let role (a : Fin 4) : Fin (S.k+2) := if h : a.val < S.k+2 then ⟨_,h⟩ else 0
  have cap : S.k+2 ≤ 4 := Nat.add_le_add_right S.small 2
  have proj (a : Fin (S.k+2)) : role (a.castLE cap) = a := by
    simp [role,a.isLt]
  choose pick valid using S.choose_role
  let box (i : Finset S.label) (x u : S.label) := c (H⁻¹ • (S.L u).residual (S.Q i x))
  let record (i : Finset S.label) (x : S.label) := fun a => box i x (pick (role a) i)
  have read (i) (mi : i ∈ S.M) (x u) (h : u ∈ i) :
      record i x ((S.color u).castLE cap) = box i x u := by
    unfold record
    rw [proj]
    exact congrArg (box i x) (S.s.inj i mi (valid _ i mi).1 h (valid _ i mi).2)
  have size (i) (mi : i ∈ S.M) (x) (hx : x ∈ i) (u) (hu : u ∈ i) :
      ‖H⁻¹ • (S.L u).residual (S.Q i x)‖ ≤ 2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ph),inv_mul_le_iff₀ ph,mul_comm H]
    exact width _ mi _ hu _ hx
  refine ⟨fun i x => code (record i x),?_⟩
  intro i mi x hx j mj y hy u hu hv eq
  have e : box j y u = box i x u := by
    rw [← read _ mj _ _ hv,← read _ mi _ _ hu,code.injective eq]
  have z := (w _ _ (size _ mj _ hy _ hv) (size _ mi _ hx _ hu) e).le
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ph),inv_mul_le_iff₀ ph] at z
  rw [Scales.residual_sub,mul_comm (ε/100)]
  exact z

theorem Faces.sub (p : Faces S c ε J H d i x V) (b : I ⊆ S.M) :
    Faces (S.within I b) c ε J H d i x V := fun _ m => p _ (b m)

theorem round (p : Setup c ε η J) (e : ‖U-V‖ ≤ c)
    (l : ‖X-Y‖ ≤ 8*inner ℝ U (X-Y)) :
    ‖X-Y‖ ≤ 16*(inner ℝ V X-inner ℝ V Y) := by
  have z := (real_inner_le_norm (U-V) (X-Y)).trans
    (mul_le_mul_of_nonneg_right e (norm_nonneg _))
  rw [inner_sub_left] at z
  rw [← inner_sub_right]
  linarith only [z,l,mul_le_mul_of_nonneg_right p.tiny (norm_nonneg (X-Y)),norm_nonneg (X-Y)]

end
end Voronoi.FixedWidth
