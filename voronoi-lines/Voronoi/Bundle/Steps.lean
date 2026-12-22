import Voronoi.Bundle.View

/-!
# Witnesses on the middle steps and two reserved steps
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

/-- A list of observations, one per edge and step. All estimates are
uniform over the list, including the first and last steps. -/
structure Steps (S : Sample R3 χ) (F : S.label → S.label → Prop) (δ R : ℝ)
    (n : ℕ) where
  row : Rows S F (n+2)
  near : ∀ t u e f, ‖view S (row t e)-view S (row u f)‖ ≤ δ/2
  grow : ∀ ⦃t u⦄, t < u → ∀ e f, R*S.d (row t e) ≤ S.d (row u f)

abbrev innerStep (i : Fin n) : Fin (n+2) := i.succ.castSucc

theorem before (t : Fin n) : (0 : Fin (n+2)) < innerStep t := Fin.lt_def.mpr (by simp [innerStep])
theorem after (t : Fin n) : innerStep t < Fin.last (n+1) := Fin.castSucc_lt_last _
theorem next {t u : Fin n} (lt : t < u) : innerStep t < innerStep u := by
  simpa only [innerStep, Fin.castSucc_lt_castSucc_iff, Fin.succ_lt_succ_iff] using lt

namespace Steps
variable (w₀ : Steps S F δ R n)
include w₀

theorem cap (tiny : δ ≤ 1) (t u e f) :
    ‖view S (w₀.row t e)-view S (w₀.row u f)‖ ≤ 1 :=
  (w₀.near t u e f).trans (by linarith only [tiny])

def middle : Rows S F n := fun i => w₀.row (innerStep i)

theorem later {t u : Fin n} (lt : t < u) (e f) :
    R*S.d (w₀.middle t e) ≤ S.d (w₀.middle u f) := w₀.grow (next lt) e f

theorem start (t : Fin n) (e f) :
    R*S.d (w₀.row 0 e) ≤ S.d (w₀.middle t f) := w₀.grow (before t) e f

theorem last (t : Fin n) (e f) :
    R*S.d (w₀.middle t e) ≤ S.d (w₀.row (Fin.last (n+1)) f) := w₀.grow (after t) e f

end Steps

end
end Voronoi.Bundle
