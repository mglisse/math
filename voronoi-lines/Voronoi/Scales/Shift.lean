import Voronoi.Scales.Plan

/-!
# Translation and restriction preserve the comparison rules
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

namespace Plan
variable (p : Plan S K c ε η J a t w tag axis)
include p

theorem pos (m : i ∈ S.M) : 0 < w i := (S.positive_d _ m).trans_le (p.lower _ m)

theorem pa (m : i ∈ S.M) : 0 < a (t i) := p.law.pos (p.pt _ m)

theorem sub (b : I ⊆ S.M) : Plan (S.within I b) K c ε η J a t w tag axis :=
  ⟨⟨fun _ h _ l => p.apart _ (b h) _ (b l)⟩,p.setup,p.law,p.unit,
    fun _ h _ hx _ l => p.aligned _ (b h) _ hx _ (b l),
    fun _ h _ hx _ l => p.cap _ (b h) _ hx _ (b l),fun _ h _ l => p.bands _ (b h) _ (b l),
    fun _ h => p.pt _ (b h),fun _ h => p.small _ (b h),fun _ h => p.size _ (b h),
    fun _ h => p.lower _ (b h),fun _ h => p.kind _ (b h),fun _ h => p.near _ (b h),
    fun _ h => p.across _ (b h),fun _ h _ hx _ l => p.respond _ (b h) _ hx _ (b l)⟩

theorem shift (O : R3) : Plan (S.inUnits O one_pos) K c ε η J a t w tag axis := by
  let T := S.inUnits O one_pos
  have r (i) : T.r i = S.r i := div_one _
  have s (i) : T.d i = S.d i := div_one _
  have g (i) : Guard.band T i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Plan T K c ε η J a t w tag axis
  refine ⟨⟨?_⟩,p.setup,p.law,p.unit,p.aligned,?_,?_,p.pt,p.small,p.size,?_,?_,p.near,?_,?_⟩
  · intro i mi j mj
    rw [g,g]
    intro b gap x hx hy eq
    rw [r,Guard.normal_shift,Guard.normal_shift,Bundle.translated_foot,Bundle.translated_foot,
      sub_sub_sub_cancel_right]
    exact p.apart _ mi _ mj b gap _ hx hy eq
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
  · intro i mi x hx y hy
    rw [s,Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right]
    exact p.across _ mi _ hx _ hy
  intro i mi x hx j mj y hy z hz
  rw [r,r,Guard.normal_shift,Guard.normal_shift,Bundle.translated_foot,Bundle.translated_foot,
    sub_sub_sub_cancel_right]
  exact p.respond _ mi _ hx _ mj _ hy _ hz

end Plan

end
end Voronoi.Scales
