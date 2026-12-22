import Voronoi.Bundle.Falling

/-!
# The graph test for the changing stretched scale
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

structure Changing (c θ E : ℝ) (s₀ : Steps S F δ R n) : Prop where
  test : ∀ t e, Thin S c θ E (s₀.row t e) e.val.1 e.val.2
  fits : ∀ t e, Restricted S c θ E (s₀.row t e)
  ratio : 402*θ ≤ δ*c
  near : ∀ e f : Edges S F, alike S c θ e.val.2 f.val.2

namespace Changing
variable {z : Steps S F δ R n} (p : Changing c θ E z)
include p

theorem row (t e) :
    Thin S c θ E (z.middle t e) e.val.1 e.val.2 := p.test (innerStep t) e

theorem uniform (d : δ ≤ 1) (r₀ : Fall c δ K R) (t u e f) :
    mass S (z.middle t e) ≤ thinRatio c^2 * mass S (z.middle u f) := by
  let l := Fin.last (n+1)
  have w := (p.row t e).gap r₀ (z.last t e f)
  have a := (p.row t e).forward (p.test l f) (p.fits _ _) (p.fits _ _)
    (z.cap d _ _ _ _) (p.near e f) (by
      linarith only [w,mul_le_mul_of_nonneg_right (p.row t e).high (p.row t e).pd.le])
  have b := (p.test l f).same (p.row u f) (p.fits _ _) (p.fits _ _) (z.cap d _ _ _ _)
  have k := thinRatio_ge (p.test l f).pc (p.test l f).cap
  exact a.trans ((mul_le_mul_of_nonneg_left b (zero_le_one.trans k)).trans_eq
    (by rw [sq,mul_assoc]))

theorem turn (d : δ ≤ 1) (r₀ : Fall c δ K R) (t e f) :
    c * aperture S (z.middle t e) ≤ θ*‖view S (z.middle t e)-view S (z.row (Fin.last (n+1)) f)‖ ∧
    θ*‖view S (z.middle t e)-view S (z.row (Fin.last (n+1)) f)‖ ≤
      2*cone (16/c)*aperture S (z.middle t e) := by
  let l := Fin.last (n+1)
  refine (p.row t e).turn (p.test l f) (p.fits _ _) (p.fits _ _) (z.cap d _ _ _ _) r₀
    (z.last t e f) ?_
  have a := (p.test l f).same (p.row t f) (p.fits _ _) (p.fits _ _) (z.cap d _ _ _ _)
  have k := thinRatio_ge (p.test l f).pc (p.test l f).cap
  exact a.trans ((mul_le_mul_of_nonneg_left (p.uniform d r₀ t t f e)
    (zero_le_one.trans k)).trans_eq (by ring))

omit p in
theorem test_graph (P : Angles χ) (q : ℕ) {z : Steps S F (P.atQ 0).δ R (P.atQ 0).b}
    (p : Changing c θ E z) (r₀ : Fall c (P.atQ 0).δ (P.atQ 0).K R) :
    Sparse univ F q (P.labels (levels S.n)) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨x,y,g⟩ := used
  let a : Edges S F := ⟨(x,y),g⟩
  have d := (P.atQ 0).small
  refine angular P q (p.test (Fin.last _) a).unit false z.middle ?_ ?_
  · intro t e
    exact (p.row t e).seen r₀.pd (z.near _ _ _ _) p.ratio (p.turn d r₀ t e a).1
  intro t u lt e f
  exact (p.row t e).growth (p.row u f) r₀ (p.turn d r₀ t e a).1 (p.turn d r₀ u f a).2
    (p.uniform d r₀ u t f e) (z.later lt e f)

end Changing

end
end Voronoi.Bundle
