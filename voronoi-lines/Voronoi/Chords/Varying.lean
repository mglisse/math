import Voronoi.Chords.LongJump

/-!
# The angular test with a variable lower cutoff for the slopes
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

structure Varying (c a θ E : ℝ) (s₀ : Steps S F δ R n) : Prop where
  test : ∀ t e, Tall S c a θ E (s₀.row t e) e.val.1 e.val.2
  narrow : ∀ e : Edges S F, 402*slope S e.val.1 e.val.2 ≤ δ*c

namespace Varying
variable {z : Steps S F δ R n} (p : Varying c a θ E z)
include p

theorem row (t e) :
    Tall S c a θ E (z.middle t e) e.val.1 e.val.2 := p.test (innerStep t) e

theorem uniform (d : δ ≤ 1) (r₀ : Fall a δ K R) (t u e f) :
    mass S (z.middle t e) ≤ thinRatio a^2 * mass S (z.middle u f) := by
  let l := Fin.last (n+1)
  have w := (p.row t e).toThin.gap r₀ (z.last t e f)
  have a := (p.row t e).forward (p.test l f) (z.cap d _ _ _ _) (by
      linarith only [w,mul_le_mul_of_nonneg_right (p.row t e).toThin.high (p.row t e).pd.le])
  have b := (p.test l f).toThin.same (p.row u f).toThin (p.test l f).fine (p.row u f).fine (z.cap d _ _ _ _)
  have k := thinRatio_ge (p.test l f).pc (p.test l f).cap
  exact a.trans ((mul_le_mul_of_nonneg_left b (zero_le_one.trans k)).trans_eq
    (by rw [sq,mul_assoc]))

theorem compare (d : δ ≤ 1) (r₀ : Fall a δ K R) (t e f) :
    mass S (z.row (Fin.last (n+1)) f) ≤ thinRatio a^3 * mass S (z.middle t e) := by
  let l := Fin.last (n+1)
  have a := (p.test l f).toThin.same (p.row t f).toThin (p.test l f).fine (p.row t f).fine (z.cap d _ _ _ _)
  have k := thinRatio_ge (p.test l f).pc (p.test l f).cap
  exact a.trans ((mul_le_mul_of_nonneg_left (p.uniform d r₀ t t f e)
    (zero_le_one.trans k)).trans_eq (by ring))

theorem turn (d : δ ≤ 1) (r₀ : Fall a δ K R) (t e f) :
    a * aperture S (z.middle t e) ≤ θ*‖view S (z.middle t e)-view S (z.row (Fin.last (n+1)) f)‖ ∧
    θ*‖view S (z.middle t e)-view S (z.row (Fin.last (n+1)) f)‖ ≤
      2*cone (16/a)*aperture S (z.middle t e) := by
  let l := Fin.last (n+1)
  exact (p.row t e).toThin.turn (p.test l f).toThin (p.row t e).fine (p.test l f).fine
    (z.cap d _ _ _ _) r₀ (z.last t e f) (p.compare d r₀ t e f)

omit p in
theorem test_graph (P : Angles χ) (q : ℕ) {z : Steps S F (P.atQ 0).δ R (P.atQ 0).b}
    (p : Varying c a θ E z) (r₀ : Fall a (P.atQ 0).δ (P.atQ 0).K R) :
    Sparse univ F q (P.labels (levels S.n)) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨x,y,g⟩ := used
  let e₀ : Edges S F := ⟨(x,y),g⟩
  have d := (P.atQ 0).small
  refine angular P q (p.test (Fin.last _) e₀).unit false z.middle ?_ ?_
  · intro t e
    let l := Fin.last ((P.atQ 0).b+1)
    have h := p.row t e
    have low := h.turn_lower (p.test l e₀) (z.cap d _ _ _ _) h.toThin.high
      (p.compare d r₀ t e e₀) (h.toThin.gap r₀ (z.last t e e₀))
    refine ⟨h.toPose,h.hit,z.near _ _ _ _,?_⟩
    apply le_of_mul_le_mul_left _ h.pos
    unfold change at low
    unfold l at low
    linarith only [low,mul_le_mul_of_nonneg_right (p.narrow e)
      (norm_nonneg (view S (z.middle t e)-view S (z.row (Fin.last ((P.atQ 0).b+1)) e₀)))]
  intro t u lt e f
  exact (p.row t e).toThin.growth (p.row u f).toThin r₀ (p.turn d r₀ t e e₀).1 (p.turn d r₀ u f e₀).2
    (p.uniform d r₀ u t f e) (z.later lt e f)

end Varying

end
end Voronoi.Chords
