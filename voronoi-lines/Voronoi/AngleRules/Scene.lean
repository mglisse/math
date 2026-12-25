import Voronoi.AngularScale.Exclude
import Voronoi.OffsetRules.Chart

/-!
# The data needed from one angular test
-/

namespace Voronoi.AngleRules

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale OffsetRules
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b c d i j h l y z x : α} {F G : α → α → Prop}
variable {W : Finset (α × α)} {L : α → Site E} {f : Frame E}
variable {ε K θ : ℝ} {H X w : α → α → ℝ}

def offset (L : α → Site E) (i : α) := ‖(L i).p‖

/-- All edge signs and reference orders are needed only on this one test. -/
structure Trial (W : Finset (α × α)) (F : α → α → Prop)
    (f : Frame E) (L : α → Site E) (ε K θ : ℝ) (H X : α → α → ℝ) : Prop
    extends Scene F f L ε K θ H X where
  basic : Scale ε K
  sub : ∀ ⦃x b⦄, (x,b) ∈ W → F x b
  ref : ∀ ⦃x b⦄, (x,b) ∈ W → ∃ a, F a b ∧ statistic f L θ a < statistic f L θ x
  lower : ∀ ⦃x b⦄, F x b → offset L x ≤ offset L b
  division : (∀ ⦃x b⦄, F x b → offset L b ≤ 2*offset L x) ∨
    ((∀ ⦃x b⦄, F x b → 2*offset L x < offset L b) ∧
     ∀ ⦃x b h l⦄, F x b → F h l → 0 < P f L θ x b → 0 < P f L θ h l)

def ratioAt (f : Frame E) (L : α → Site E) (θ : ℝ) (x b : α) :=
  peak f ((L b).p-(L x).p) θ / peak f ((L b).u-(L x).u) θ

theorem peak_ne (s : Scene F f L ε K θ H X) (p : F x b) :
    peak f ((L b).u-(L x).u) θ ≠ 0 := by
  have t := center_bound f ((L b).u-(L x).u) s.pos
  have g := s.positive p
  unfold D at g
  intro u
  rw [u,mul_zero,abs_of_pos g] at t
  exact g.not_ge t

end
end Voronoi.AngleRules
