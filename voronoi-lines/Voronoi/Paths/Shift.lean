import Voronoi.Paths.Plan

/-!
# Retaining the local tests under restriction and translation
-/

namespace Voronoi.Paths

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

theorem bridge.unshift (p : bridge (S.inUnits O one_pos) b d i x j y u) :
    bridge S b d i x j y u := by
  obtain ⟨l,h⟩ := p
  rw [Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right] at l h
  exact ⟨l,h⟩

theorem Answer.shift (p : Answer S c ε J b T D i x V) (O : R3) :
    Answer (S.inUnits O one_pos) c ε J b T D i x V := by
  intro j mj y my u hu span
  have r (i) : (S.inUnits O one_pos).r i = S.r i := div_one _
  rw [r,r,Guard.normal_shift,Guard.normal_shift]
  exact p j mj y my u hu span.unshift

theorem Direct.sub (h : Direct S c ε J t w tag i x V) (b : I ⊆ S.M) :
    Direct (S.within I b) c ε J t w tag i x V :=
  fun _ m => h _ (b m)

theorem Direct.shift (p : Direct S c ε J t w tag i x V) (O : R3) :
    Direct (S.inUnits O one_pos) c ε J t w tag i x V := by
  intro j mj y my u h l eq
  have r (i) : (S.inUnits O one_pos).r i = S.r i := div_one _
  unfold Scales.Tests
  rw [Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right,
    r,r,Guard.normal_shift,Guard.normal_shift]
  exact p j mj y my u h l eq

namespace Plan
variable (p : Plan S K c ε η J a t w tag axis)
include p

theorem pos (m : i ∈ S.M) : 0 < w i := p.toCriteria.pos m

theorem sub (b : I ⊆ S.M) : Plan (S.within I b) K c ε η J a t w tag axis :=
  ⟨⟨p.setup,fun _ h _ hx _ l => p.aligned _ (b h) _ hx _ (b l),
    fun _ h _ hx _ l => p.cap _ (b h) _ hx _ (b l),fun _ h _ l => p.bands _ (b h) _ (b l),
    fun _ h => p.pt _ (b h),fun _ h => p.strong _ (b h),fun _ h => p.lower _ (b h)⟩,
    p.pk,p.small,p.unit,fun _ h => p.pa _ (b h),fun _ h => p.kind _ (b h),
    fun _ h _ l => p.scale _ (b h) _ (b l),fun _ h _ l => p.apart _ (b h) _ (b l),
    fun _ h _ l => p.across _ (b h) _ (b l),fun _ h _ hx =>
      (p.respond _ (b h) _ hx).imp (·.sub b) (·.sub b)⟩

theorem shift (O : R3) : Plan (S.inUnits O one_pos) K c ε η J a t w tag axis := by
  let T := S.inUnits O one_pos
  have r (i) : T.r i = S.r i := div_one _
  have s (i) : T.d i = S.d i := div_one _
  have g (i) : Guard.band T i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Plan T K c ε η J a t w tag axis
  refine ⟨⟨p.setup,p.aligned,?_,?_,p.pt,p.strong,?_⟩,p.pk,p.small,p.unit,p.pa,?_,p.scale,?_,?_,
    fun i m x h => (p.respond i m x h).imp (·.shift O) (·.shift O)⟩
  · intro i mi x hx j mj y hy
    rw [Guard.normal_shift,Guard.normal_shift]
    exact p.cap _ mi _ hx _ mj _ hy
  · intro i mi j mj
    rw [r,r,g,g]
    exact p.bands _ mi _ mj
  · intro i mi
    rw [s]
    exact p.lower _ mi
  · intro i mi
    rw [s]
    exact p.kind _ mi
  · intro i mi j mj
    rw [g,g]
    intro b gap x hx hy
    rw [r,Guard.normal_shift,Guard.normal_shift,Bundle.translated_foot,Bundle.translated_foot,
      sub_sub_sub_cancel_right]
    exact p.apart _ mi _ mj b gap _ hx hy
  intro i mi j mj
  rw [s]
  intro gap le x hx y hy
  rw [Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right]
  exact p.across _ mi _ mj gap le _ hx _ hy

end Plan

end
end Voronoi.Paths
