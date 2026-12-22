import Voronoi.FixedWidth.Tags
import Voronoi.FixedWidth.Separate

/-!
# The reported diameter of a retained mark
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

def report (S : Sample R3 χ) (δ : ℝ) (root : Finset S.label → Finset S.label)
    (i : Finset S.label) :=
  if i = root i then S.d (root i) else fraction δ*S.d (root i)

structure Report (S : Sample R3 χ) (c ε η J H δ : ℝ) (a t : Finset S.label → ℝ)
    (I : Finset (Finset S.label)) (root : Finset S.label → Finset S.label) (n : ℕ) : Prop
    extends Data S c ε η J H δ a t, Assignment S I root 2 η δ (travel H δ ∘ S.d) n

namespace Report
variable (p : Report S c ε η J H δ a t I root n)
include p

theorem upper (m : i ∈ I) : report S δ root i ≤ S.d (root i) := by
  unfold report
  split
  · exact le_rfl
  have d := S.positive_d _ (p.mem m)
  linarith only [mul_le_mul_of_nonneg_right p.shrink d.le,d]

theorem reduced (m : i ∈ I) : fraction δ*S.d (root i) ≤ report S δ root i := by
  unfold report
  split
  · have d := S.positive_d _ (p.mem m)
    linarith only [mul_le_mul_of_nonneg_right p.shrink d.le,d]
  exact le_rfl

theorem positive (m : i ∈ I) : 0 < report S δ root i :=
  (mul_pos p.pf (S.positive_d _ (p.mem m))).trans_le (p.reduced m)

theorem type_of (m : i ∈ I) :
    S.d i = report S δ root i ∨ S.d i ≤ η/100000*report S δ root i := by
  unfold report
  split
  next e => exact .inl (congrArg S.d e)
  next ne => exact .inr (p.short (p.sub m) (p.mem m) (((reached (p.path _ m).2).resolve_left ne).2))

theorem below (m : i ∈ I) : S.d i ≤ report S δ root i := by
  rcases p.type_of m with e|e
  · exact e.le
  linarith only [e,mul_le_mul_of_nonneg_right p.setup.hc (p.positive m).le,p.positive m]

theorem faces (m : i ∈ I) (h : x ∈ i) :
    ∃ V, ‖V‖ = 1 ∧ Faces S c ε J H (report S δ root i) i x V := by
  unfold report
  split
  next e =>
    rw [← congrArg S.d e]
    exact p.initial (p.sub m) h
  next u =>
    exact p.borrower (p.sub m) h (p.loan (p.mem m) (p.sub m) (p.path _ m).2 p.cost u h)

/-- Compare only two initial marks or two borrowers. The same factor
then relates both reported diameters to their initial diameters. -/
theorem lift_gap (eq : i = root i ↔ j = root j)
    (g : 2*report S δ root i ≤ report S δ root j) :
    2*S.d (root i) ≤ S.d (root j) := by
  unfold report at g
  by_cases e : i = root i
  · rwa [if_pos e,if_pos (eq.mp e)] at g
  rw [if_neg e,if_neg (mt eq.mpr e),mul_left_comm] at g
  exact le_of_mul_le_mul_left g p.pf

end Report

end
end Voronoi.FixedWidth
