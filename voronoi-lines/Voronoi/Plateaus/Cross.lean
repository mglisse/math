import Voronoi.Plateaus.Grow
import Voronoi.Paths.Combined

/-!
# Comparisons between different ranges use the actual diameter
-/

namespace Voronoi.Plateaus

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

variable {h W₀ : Finset S.label → ℝ} {x' y' : S.label}
variable {F₀ : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ}

structure Cross (S : Sample R3 χ) (c ε η J : ℝ) (a t h w : Finset S.label → ℝ)
    (tag : Keys S n) (axis : Fin n → R3) : Prop
    extends Scales.Criteria S c ε η J t S.d where
  unit : ∀ k, ‖axis k‖ = 1
  pa : ∀ i ∈ S.M, 0 < a i
  below : ∀ i ∈ S.M, S.d i ≤ w i
  big : ∀ i ∈ S.M, ∀ j ∈ S.M, h i < h j → 4*w i ≤ S.d j
  scale : ∀ i ∈ S.M, ∀ j ∈ S.M, h i < h j → Scales.Jump η (t i) (t j)
  apart : ∀ i ∈ S.M, ∀ j ∈ S.M, Guard.band S i = Guard.band S j →
    h i < h j → ∀ x ∈ i, x ∈ j →
      J*S.d i ≤ ‖S.Q i x-S.Q j x‖ ∨ J*t i ≤ S.r i*‖normal S i x-normal S j x‖
  across : ∀ i ∈ S.M, ∀ j ∈ S.M, h i < h j → ∀ x ∈ i, ∀ y ∈ i,
    ‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ ε/100000*a j*S.d j
  respond : ∀ i ∈ S.M, ∀ x ∈ i,
    Answer S c ε J (a i) (t i) (S.d i) i x (axis (tag i x))

namespace Cross
variable (p : Cross S c ε η J a t h w tag axis)
include p

theorem pos (m : i ∈ S.M) : 0 < w i := (S.positive_d _ m).trans_le (p.below _ m)

theorem mono (mi : i ∈ S.M) (mj : j ∈ S.M) (d : w i ≤ w j) : h i ≤ h j := by
  by_contra! deny
  linarith only [p.big _ mj _ mi deny,p.below _ mi,d,p.pos mj]

theorem sub (b : I ⊆ S.M) : Cross (S.within I b) c ε η J a t h w tag axis :=
  ⟨⟨p.setup,fun _ l _ hx _ m => p.aligned _ (b l) _ hx _ (b m),
    fun _ l _ hx _ m => p.cap _ (b l) _ hx _ (b m),fun _ l _ m => p.bands _ (b l) _ (b m),
    fun _ l => p.pt _ (b l),fun _ l => p.strong _ (b l),fun _ _ => le_rfl⟩,
    p.unit,fun _ l => p.pa _ (b l),fun _ l => p.below _ (b l),
    fun _ l _ m => p.big _ (b l) _ (b m),fun _ l _ m => p.scale _ (b l) _ (b m),
    fun _ l _ m => p.apart _ (b l) _ (b m),fun _ l _ m => p.across _ (b l) _ (b m),
    fun _ l _ hx => (p.respond _ (b l) _ hx).sub b⟩

theorem shift (O : R3) : Cross (S.inUnits O one_pos) c ε η J a t h w tag axis := by
  let T := S.inUnits O one_pos
  have r (i) : T.r i = S.r i := div_one _
  have s (i) : T.d i = S.d i := div_one _
  have g (i) : Guard.band T i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Cross T c ε η J a t h w tag axis
  refine ⟨⟨p.setup,p.aligned,?_,?_,p.pt,?_,fun _ _ => le_rfl⟩,p.unit,p.pa,?_,?_,p.scale,?_,?_,?_⟩
  · intro i mi x hx j mj y hy
    rw [Guard.normal_shift,Guard.normal_shift]
    exact p.cap _ mi _ hx _ mj _ hy
  · intro i mi j mj
    rw [r,r,g,g]
    exact p.bands _ mi _ mj
  · intro i mi
    rw [s]
    exact p.strong _ mi
  · intro i mi
    rw [s]
    exact p.below _ mi
  · intro i mi j mj
    rw [s]
    exact p.big _ mi _ mj
  · intro i mi j mj
    rw [g,g]
    intro b gap x hx hy
    rw [s,r,Guard.normal_shift,Guard.normal_shift,Bundle.translated_foot,
      Bundle.translated_foot,sub_sub_sub_cancel_right]
    exact p.apart _ mi _ mj b gap _ hx hy
  · intro i mi j mj gap x hx y hy
    rw [s,Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right]
    exact p.across _ mi _ mj gap _ hx _ hy
  intro i mi x hx
  rw [s]
  exact (p.respond _ mi _ hx).shift O

theorem compare (u₀ : Pinned S a S.d ε s i x y z) (v₀ : Pinned S a S.d ε s j x' y' z')
    (r : u = x ∨ u = y) (r' : u = x' ∨ u = y') :
    Scales.Tests S J c t i z j z' (axis (tag i z)) := by
  intro g
  refine p.respond _ u₀.hit.mem _ u₀.mem _ v₀.hit.mem _ v₀.mem _ (u₀.hit.mem_of r)
    (Plan.connect_of p.pa (Scales.fine p.setup).pe S.positive_d u₀ v₀ r r') g _ ?_
  rw [sub_self,norm_zero,mul_zero]
  exact mul_nonneg p.setup.pe.le (mul_nonneg (by norm_num) (p.pt _ u₀.hit.mem).le)

theorem rules (s : ℝ) :
    Scales.Rules S c ε η J t S.d tag axis s (Pinned S a S.d ε s) (fun i j => h i < h j) := by
  refine ⟨p.toCriteria,p.unit,fun _ _ _ _ l => l.toPin,?_⟩
  intro i j x y z x' y' z' u k l e r r' b v gap
  have u₀ := p.compare l e r r'
  have v₀ := p.compare e l r' r
  rw [b] at u₀
  rw [v] at v₀
  refine ⟨p.toCriteria.ordered l.hit.mem e.hit.mem (.inr (p.scale _ l.hit.mem _ e.hit.mem gap))
    u₀ v₀,?_⟩
  rintro rfl band
  exact p.apart _ l.hit.mem _ e.hit.mem band gap _ l.mem e.mem

end Cross

end
end Voronoi.Plateaus
