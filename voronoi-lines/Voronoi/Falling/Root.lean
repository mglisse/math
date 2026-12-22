import Voronoi.Falling.Rows

/-!
# The hypotheses of the root test and the colors it needs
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

structure Root (S : Sample R3 χ) (c ε η J : ℝ) (a t h w : Finset S.label → ℝ) : Prop
    extends Rows S c ε η J a t h where
  below : ∀ i ∈ S.M, S.d i ≤ w i
  big : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*w i ≤ w j → 4*w i ≤ S.d j
  jump : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*w i ≤ w j → Scales.Jump η (t i/2) (t j/2)
  apart : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*w i ≤ w j → Guard.band S i = Guard.band S j →
    ∀ x ∈ i, x ∈ j → J*S.d i ≤ ‖S.Q i x-S.Q j x‖ ∨
      J*(t i/2) ≤ S.r i*‖normal S i x-normal S j x‖

structure RootTest (S : Sample R3 χ) (c ε η J : ℝ) (a t h w : Finset S.label → ℝ)
    (tag : Keys S n) (axis : Fin n → R3) : Prop extends Root S c ε η J a t h w where
  unit : ∀ k, ‖axis k‖ = 1
  close : Close S ε h tag
  respond : ∀ i ∈ S.M, ∀ x ∈ i,
    Answer S c ε J (a i) (t i/2) (S.d i) i x (axis (tag i x))

abbrev total (n m : ℕ) := Fintype.card (Fin n × Fin m)

namespace Root
variable (b : Root S c ε η J a t h w)
include b

theorem size_pos (mi : i ∈ S.M) : 0 < w i := (S.positive_d _ mi).trans_le (b.below _ mi)

theorem sub (d : I ⊆ S.M) : Root (S.within I d) c ε η J a t h w :=
  ⟨b.toRows.sub d,fun _ m => b.below _ (d m),fun _ m _ l => b.big _ (d m) _ (d l),
    fun _ m _ l => b.jump _ (d m) _ (d l),fun _ m _ l => b.apart _ (d m) _ (d l)⟩

theorem shift (O : R3) : Root (S.inUnits O one_pos) c ε η J a t h w := by
  let T := S.inUnits O one_pos
  have r (i) : T.r i = S.r i := div_one _
  have s (i) : T.d i = S.d i := div_one _
  have g (i) : Guard.band T i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Root T c ε η J a t h w
  refine ⟨b.toRows.shift O,?_,?_,b.jump,?_⟩
  · intro i mi
    rw [s]
    exact b.below _ mi
  · intro i mi j mj
    rw [s]
    exact b.big _ mi _ mj
  intro i mi j mj t
  rw [g,g]
  intro eq x hx hy
  rw [s,r,Guard.normal_shift,Guard.normal_shift,Bundle.translated_foot,
    Bundle.translated_foot,sub_sub_sub_cancel_right]
  exact b.apart _ mi _ mj t eq _ hx hy

theorem criteria : Scales.Criteria S c ε η J (fun i => t i/2) S.d :=
  ⟨b.setup,b.dir,b.cap,b.bands,fun _ m => half_pos (b.pt _ m),fun _ m => b.toRows.strong m,
    fun _ _ => le_rfl⟩

theorem make (d : Plateaus.Axes (χ:=χ) c ε J n) (col : Coloring (χ:=χ) ε m) :
    ∃ (l : Keys S (total n m)), ∃ v, RootTest S c ε η J a t h w l v := by
  obtain ⟨z,v,unit,answer⟩ := d S a (fun i => t i/2) S.d (fun _ mi _ hx => b.toRows.answer mi hx)
  obtain ⟨q,r⟩ := col S h b.pos (fun _ mi _ hu _ hx => b.toRows.high mi hu hx)
  let enc := Fintype.equivFin (Fin n × Fin m)
  let code := fun i x => enc (z i x,q i x)
  let axis := fun k => v (enc.symm k).1
  refine ⟨code,axis,b,fun _ => unit _,?_,?_⟩
  · intro i mi x hx j mj y hy u hu hv same eq
    exact r _ mi _ hx _ mj _ hy _ hu hv same (congrArg Prod.snd (enc.injective eq))
  intro i mi x hx
  simpa only [axis,code,Equiv.symm_apply_apply] using answer i mi x hx

end Root

end
end Voronoi.Falling
