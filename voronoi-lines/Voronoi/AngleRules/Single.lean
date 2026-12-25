import Voronoi.AngleRules.Scene

/-!
# One slope suffices for the scale comparison
-/

namespace Voronoi.AngleRules

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale OffsetRules
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b c d i j h l y z x : α} {F G : α → α → Prop}
variable {W : Finset (α × α)} {L : α → Site E} {f : Frame E}
variable {ε K θ : ℝ} {H X w : α → α → ℝ}

namespace Trial
variable (s : Trial W F f L ε K θ H X)
include s

theorem single (far : ∀ ⦃x b⦄, F x b → 2*offset L x < offset L b)
    (sg : ∀ ⦃x b h l⦄, F x b → F h l → 0 < P f L θ x b → 0 < P f L θ h l) :
    Moment F f L ε K θ H X (ratioAt f L θ) 1 := by
  have eq ⦃x b⦄ (p : F x b) : ratioAt f L θ x b * peak f ((L b).u-(L x).u) θ =
      peak f ((L b).p-(L x).p) θ :=
    div_mul_cancel₀ _ (peak_ne s.toScene p)
  refine ⟨s.toScene,s.basic,far,?_,le_rfl,?_,sg⟩
  · intro x b p
    exact at_minimum s.basic (s.near (fst p)) (s.near (snd p)) s.pos s.size (far p) (eq p)
  intro x b p
  rw [mul_one]
  exact eq p

theorem large_offset (xb : (x,b) ∈ W) (xd : (x,d) ∈ W)
    (bd : statistic f L θ b < statistic f L θ d) :
    jump K*(48*ε*H x d*θ) < offset L b := by
  obtain ⟨_,ab,a⟩ := s.ref xb
  exact s.large s.basic ab (s.sub xb) (s.sub xd) a bd (s.lower (s.sub xb))

theorem reverse_offset (xb : (x,b) ∈ W) (xd : (x,d) ∈ W)
    (bd : statistic f L θ b < statistic f L θ d) : offset L d < offset L b := by
  have p := mul_le_mul_of_nonneg_right s.basic.large
    (mul_pos (mul_pos s.basic.pos (s.center (s.sub xd)).pos) s.pos).le
  unfold offset
  have q := s.large_offset xb xd bd
  unfold offset at q
  linarith only [q,(s.center (s.sub xd)).off₂,p,norm_nonneg (L d).p]

end Trial

end
end Voronoi.AngleRules
