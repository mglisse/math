import Voronoi.Falling.Test

/-!
# Restricting and translating borrower data
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

theorem shifted (S : Sample R3 χ) (O : R3) (i : Finset S.label) (u x : S.label) :
    ((S.inUnits O one_pos).L u).residual ((S.inUnits O one_pos).Q i x) =
      (S.L u).residual (S.Q i x) := by
  rw [Bundle.translated_foot]
  simpa only [Site.moved,inv_one,one_smul] using (S.L u).inUnits_residual O 1 (S.Q i x)

namespace Borrow
variable (b : Borrow S c ε η J h w p)
include b

theorem sub (d : I ⊆ S.M) : Borrow (S.within I d) c ε η J h w p :=
  ⟨⟨b.setup,fun _ m _ hx _ l => b.aligned _ (d m) _ hx _ (d l),
    fun _ m _ hx _ l => b.cap _ (d m) _ hx _ (d l),fun _ m _ l => b.bands _ (d m) _ (d l),
    fun _ m => b.pt _ (d m),fun _ m => b.strong _ (d m),fun _ m => b.lower _ (d m)⟩,
    fun _ m => b.short _ (d m),fun _ m => b.posH _ (d m),fun _ m => b.width _ (d m),
    fun _ m => b.wide _ (d m),fun _ m => b.le _ (d m),fun _ m => b.cost _ (d m),
    fun _ m _ l => b.order _ (d m) _ (d l),fun _ m _ l => b.gap _ (d m) _ (d l),
    fun _ m _ l => b.scale _ (d m) _ (d l),fun _ m _ l => b.separate _ (d m) _ (d l),
    fun _ m _ hx _ l => b.force _ (d m) _ hx _ (d l)⟩

theorem shift (O : R3) : Borrow (S.inUnits O one_pos) c ε η J h w p := by
  let T := S.inUnits O one_pos
  have r (i) : T.r i = S.r i := div_one _
  have s (i) : T.d i = S.d i := div_one _
  have g (i) : Guard.band T i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Borrow T c ε η J h w p
  refine ⟨⟨b.setup,b.aligned,?_,?_,b.pt,b.strong,?_⟩,?_,b.posH,?_,?_,?_,b.cost,?_,b.gap,
    b.scale,?_,?_⟩
  · intro i mi x hx j mj y hy
    rw [Guard.normal_shift,Guard.normal_shift]
    exact b.cap _ mi _ hx _ mj _ hy
  · intro i mi j mj
    rw [r,r,g,g]
    exact b.bands _ mi _ mj
  · intro i mi
    rw [s]
    exact b.lower _ mi
  · intro i mi
    rw [s]
    exact b.short _ mi
  · intro i mi u hu x hx
    rw [shifted]
    exact b.width _ mi _ hu _ hx
  · intro i mi
    obtain ⟨u,a,x,l,t⟩ := b.wide _ mi
    exact ⟨u,a,x,l,by rw [shifted]; exact t⟩
  · intro i mi
    rw [s]
    exact b.le _ mi
  · intro i mi j mj
    rw [s,s]
    exact b.order _ mi _ mj
  · intro i mi j mj t
    rw [g,g]
    intro eq x hx hy
    rw [r,Guard.normal_shift,Guard.normal_shift,Bundle.translated_foot,
      Bundle.translated_foot,sub_sub_sub_cancel_right]
    exact b.separate _ mi _ mj t eq _ hx hy
  intro i mi x hx j mj y hy
  rw [r,r,Guard.normal_shift,Guard.normal_shift,Bundle.translated_foot,
    Bundle.translated_foot,sub_sub_sub_cancel_right]
  exact b.force _ mi _ hx _ mj _ hy

end Borrow

end
end Voronoi.Falling
