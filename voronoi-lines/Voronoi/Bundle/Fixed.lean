import Voronoi.Bundle.Rising
import Voronoi.Bundle.Steps

/-!
# The graph test for the fixed transverse scale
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

structure Fixed (c θ h : ℝ) (s₀ : Steps S F δ R n) : Prop where
  test : ∀ t e, Chord S c θ h (s₀.row t e) e.val.1 e.val.2
  fits : ∀ t e, Fine S c θ h (s₀.row t e)
  ratio : ∀ t e, 402*h ≤ δ*c^2*S.d (s₀.row t e)
  near : ∀ e f : Edges S F, close S c h e.val.1 f.val.1 ∧ close S c h e.val.2 f.val.2

namespace Fixed
variable {z : Steps S F δ R n} (p : Fixed c θ h z)
include p

theorem row (t e) :
    Chord S c θ h (z.middle t e) e.val.1 e.val.2 := p.test (innerStep t) e

theorem first (d : δ ≤ 1) (r₀ : Rise c δ K R) (t e f) :
    levelCost c * mass S (z.row 0 e) ≤ c^2 * mass S (z.middle t f) ∧
    mass S (z.row 0 e) ≤ mass S (z.middle t f) :=
  (p.test 0 e).early (p.row t f) r₀ (p.near e f).1 (p.near e f).2
    (z.cap d _ _ _ _) (p.fits _ _) (p.fits _ _) (z.start t e f)

theorem turn (d : δ ≤ 1) (r₀ : Rise c δ K R) (t e f) :
    c^2 * mass S (z.middle t e) ≤ h*‖view S (z.middle t e)-view S (z.row 0 f)‖ ∧
    h*‖view S (z.middle t e)-view S (z.row 0 f)‖ ≤ 2*turnCost c*mass S (z.middle t e) := by
  refine ⟨(p.row t e).between (p.test 0 f) (p.test 0 e) (p.first d r₀ t e e).1
    (p.first d r₀ t f e).1 ((p.test 0 e).distance (p.test 0 f) (p.near e f).1 (p.near e f).2
      (z.cap d _ _ _ _)),?_⟩
  have b := (p.row t e).distance (p.test 0 f) (p.near e f).1 (p.near e f).2 (z.cap d _ _ _ _)
  linarith only [b,mul_le_mul_of_nonneg_left (p.first d r₀ t f e).2
    (turn_pos (p.row t e).pc).le]

theorem uniform (d : δ ≤ 1) (w₀ : 1 ≤ R) (t u e f) :
    aperture S (z.middle t e) ≤ chordRatio c^2 * aperture S (z.middle u f) := by
  let l := Fin.last (n+1)
  have a := (p.row t e).forward (p.test l f) (p.near e f).1 (p.near e f).2
    (z.cap d _ _ _ _) (p.fits _ _) (p.fits _ _)
    ((le_mul_of_one_le_left (p.row t e).pd.le w₀).trans (z.last t e f))
  have b := (p.test l f).same (p.row u f) (z.cap d _ _ _ _) (p.fits _ _) (p.fits _ _)
  have k := chordRatio_ge (p.test l f).pc (p.test l f).cap
  exact a.trans ((mul_le_mul_of_nonneg_left b (zero_le_one.trans k)).trans_eq
    (by rw [sq,mul_assoc]))

omit p in
theorem test_graph (P : Angles χ) (q : ℕ) {z : Steps S F (P.atQ 0).δ R (P.atQ 0).b}
    (p : Fixed c θ h z) (r₀ : Rise c (P.atQ 0).δ (P.atQ 0).K R) :
    Sparse univ F q (P.labels (levels S.n)) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨x,y,g⟩ := used
  let a : Edges S F := ⟨(x,y),g⟩
  have d := (P.atQ 0).small
  refine angular P q (p.test 0 a).unit true z.middle ?_ ?_
  · intro t e
    exact (p.row t e).seen r₀.pd (z.near _ _ _ _) (p.ratio _ _) (p.turn d r₀ t e a).1
  intro t u lt e f
  exact (p.row t e).growth (p.row u f) r₀ (p.turn d r₀ u f a).1 (p.turn d r₀ t e a).2
    (p.uniform d r₀.one t u e f) (z.later lt e f)

end Fixed

end
end Voronoi.Bundle
