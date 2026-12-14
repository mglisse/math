import Voronoi.Exponent.SidePressure

/-!
# Uniform choices for Section 8.4

The local comparison accuracy is fixed first. A smaller horizontal
mesh is used for the common slice. The thin chart for that slice
uses a fixed small multiple of the smallest large cost.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n m l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

structure Accuracy (ξ ω τ ρ ζ : ℝ) : Prop where
  px : 0 < ξ
  tiny : ξ ≤ 1
  acc : Local.Accuracy 100000000 ξ ξ (1/10000000000000000) 1
  pw : 0 < ω
  motion : 10000000000*ω ≤ ξ
  pt : 0 < τ
  thin : 100000*τ ≤ ω
  pr : 0 < ρ
  small : ρ ≤ 1/1000000000000000
  slope : 1000000000*ρ ≤ ω
  align : 100*ρ ≤ τ*ξ
  pz : 0 < ζ
  window : 10000*ζ ≤ ρ*τ

theorem accuracy : ∃ ξ ω τ ρ ζ, Accuracy ξ ω τ ρ ζ := by
  obtain ⟨η,pe,h⟩ := Local.accuracy (by norm_num : (1:ℝ) ≤ 100000000)
    (by norm_num : (0:ℝ) < 1/10000000000000000)
  obtain ⟨x,p,g⟩ := h η pe.le le_rfl 1 one_pos
  let ξ := min x η
  have px : 0 < ξ := by unfold ξ; positivity
  have b := g ξ px.le (min_le_left _ _)
  have acc : Local.Accuracy 100000000 ξ ξ (1/10000000000000000) 1 := by
    refine ⟨b.big,b.err,b.err,b.tiny,b.bound,b.small,?_,b.center⟩
    have le : ξ ≤ η := min_le_right _ _
    have c := b.gradient
    unfold gradErr at c ⊢
    have pos := zero_le_one.trans (cost_bounds (by norm_num : (1:ℝ) ≤ 100000000)).1
    linarith only [c,mul_le_mul_of_nonneg_left le pos]
  let ω := ξ/10000000000
  let τ := ω/100000
  let ρ := min (1/1000000000000000) (min (ω/1000000000) (τ*ξ/100))
  let ζ := ρ*τ/10000
  have pw : 0 < ω := by unfold ω; positivity
  have pt : 0 < τ := by unfold τ; positivity
  have pr : 0 < ρ := by unfold ρ; positivity
  have v := le_min_iff.mp (show ρ ≤ min (ω/1000000000) (τ*ξ/100) from min_le_right _ _)
  exact ⟨ξ,ω,τ,ρ,ζ,px,b.tiny,acc,pw,by unfold ω; linarith,pt,by unfold τ; linarith,
    pr,min_le_left _ _,by linarith only [v.1],by linarith only [v.2],by unfold ζ; positivity,
    by unfold ζ; linarith⟩

namespace Accuracy

variable (b : Accuracy ξ ω τ ρ ζ)
include b

theorem omega : ω ≤ 1/10000000000 := by linarith only [b.motion,b.tiny]
theorem tau : τ ≤ 1/2 := by linarith only [b.thin,b.omega]
theorem zeta : ζ ≤ 1/2 := by
  linarith only [b.small,b.window,mul_le_mul_of_nonneg_left b.tau b.pr.le]
theorem span : 3000*ζ ≤ ρ := by
  linarith only [b.pz,b.window,mul_le_mul_of_nonneg_left b.tau b.pr.le]
theorem cap : 5000*ζ ≤ τ := by
  linarith only [b.pz,b.window,mul_le_mul_of_nonneg_right b.small b.pt.le,b.pt]

theorem gap (wide : 80000 ≤ ξ^2*κ) : 80000 ≤ ξ*κ := by
  have pk : 0 < κ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) wide) (sq_nonneg _)
  exact wide.trans (mul_le_mul_of_nonneg_right
    (pow_le_of_le_one b.px.le b.tiny (by decide : (2:ℕ) ≠ 0)) pk.le)

end Accuracy
end Voronoi.Exponent.NearFoot
