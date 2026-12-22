import Voronoi.Stations.Comparison
import Voronoi.Stations.Angular

/-!
# Data needed by both graph tests
-/

namespace Voronoi.Stations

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
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- `size` is used by the spatial order. `diam` and `time` refer to the
assigned root. `length` is the amount forced by a large turn. -/
structure Data (α : Type) where
  size : Finset α → ℝ
  diam : Finset α → ℝ
  length : Finset α → ℝ
  time : Finset α → ℝ
  code : Finset α → α → Bool
  frame : Frame R3

structure Board (S : Sample R3 χ) (c ε η J : ℝ) (B : Data S.label) : Prop where
  setup : Setup c ε η J
  big : 1000000000000 ≤ J
  aligned : Aligned S c
  cap : Common S c
  caps : Caps S B.frame
  bands : BandGap J S
  report : ∀ i ∈ S.M, S.d i ≤ B.size i
  base : ∀ i ∈ S.M, S.d i ≤ B.diam i
  fit : ∀ i ∈ S.M, B.size i ≤ B.length i
  first : ∀ i ∈ S.M, B.diam i ≤ B.length i
  last : ∀ i ∈ S.M, B.length i ≤ B.time i
  thin : ∀ i ∈ S.M, 1000000000*S.d i ≤ B.length i
  answer : ∀ i ∈ S.M, ∀ x ∈ i, ∀ j ∈ S.M, x ∈ j →
    10*‖S.Q j x-S.Q i x‖ ≤ B.diam i →
    Large (S.r i) (S.r j) (B.time i) ‖normal S i x-normal S j x‖ →
    Turn S i j x (Angular.axes B.frame (B.code i x)) (B.length i)

/-- A plan supplies the gap and separation in the spatial order.
For other orders we can check these directly on the tested steps. -/
structure Plan (S : Sample R3 χ) (c ε η J : ℝ) (B : Data S.label) : Prop
    extends Board S c ε η J B where
  jump : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*B.size i ≤ B.size j →
    10000000000000000*B.time i ≤ B.diam j
  apart : ∀ i ∈ S.M, ∀ j ∈ S.M, 2*B.size i ≤ B.size j →
    Guard.band S i = Guard.band S j → ∀ x ∈ i, x ∈ j →
    J*B.diam i ≤ ‖S.Q i x-S.Q j x‖ ∨ J*(B.time i/2) ≤ S.r i*‖normal S i x-normal S j x‖

variable {B : Data S.label}

namespace Board
variable (p₀ : Board S c ε η J B)
include p₀

theorem pd (mi : i ∈ S.M) : 0 < B.diam i := (S.positive_d _ mi).trans_le (p₀.base _ mi)
theorem ps (mi : i ∈ S.M) : 0 < B.size i := (S.positive_d _ mi).trans_le (p₀.report _ mi)
theorem pl (mi : i ∈ S.M) : 0 < B.length i := (p₀.pd mi).trans_le (p₀.first _ mi)
theorem pt (mi : i ∈ S.M) : 0 < B.time i := (p₀.pl mi).trans_le (p₀.last _ mi)

theorem sub (d : I ⊆ S.M) : Board (S.within I d) c ε η J B :=
  ⟨p₀.setup,p₀.big,fun _ m _ hx _ l => p₀.aligned _ (d m) _ hx _ (d l),
    fun _ m _ hx _ l => p₀.cap _ (d m) _ hx _ (d l),
    ⟨fun _ m => p₀.caps.direction _ (d m),fun _ m => p₀.caps.near _ (d m)⟩,
    fun _ m _ l => p₀.bands _ (d m) _ (d l),
    fun _ m => p₀.report _ (d m),fun _ m => p₀.base _ (d m),fun _ m => p₀.fit _ (d m),
    fun _ m => p₀.first _ (d m),fun _ m => p₀.last _ (d m),fun _ m => p₀.thin _ (d m),
    fun _ m _ hx _ l h q w => let a₀ := p₀.answer _ (d m) _ hx _ (d l) h q w
      ⟨a₀.angle,a₀.amount⟩⟩

theorem shift (O : R3) : Board (S.inUnits O one_pos) c ε η J B := by
  let T := S.inUnits O one_pos
  have r (i) : T.r i = S.r i := div_one _
  have s (i) : T.d i = S.d i := div_one _
  have g (i) : Guard.band T i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Board T c ε η J B
  refine ⟨p₀.setup,p₀.big,p₀.aligned,?_,⟨p₀.caps.direction,?_⟩,?_,?_,?_,p₀.fit,p₀.first,
    p₀.last,?_,?_⟩
  · intro i mi x hx j mj y hy
    rw [Guard.normal_shift,Guard.normal_shift]
    exact p₀.cap _ mi _ hx _ mj _ hy
  · intro i mi x hx
    rw [Guard.normal_shift]
    exact p₀.caps.near _ mi _ hx
  · intro i mi j mj
    rw [r,r,g,g]
    exact p₀.bands _ mi _ mj
  · intro i mi
    rw [s]
    exact p₀.report _ mi
  · intro i mi
    rw [s]
    exact p₀.base _ mi
  · intro i mi
    rw [s]
    exact p₀.thin _ mi
  intro i mi x hx j mj h
  rw [r,r,Guard.normal_shift,Guard.normal_shift,Bundle.translated_foot,
    Bundle.translated_foot,sub_sub_sub_cancel_right]
  intro d e
  have a₀ := p₀.answer _ mi _ hx _ mj h d e
  constructor
  · unfold value
    rw [Guard.normal_shift,Guard.normal_shift]
    exact a₀.angle
  rw [r,Guard.normal_shift,Guard.normal_shift]
  exact a₀.amount

end Board

namespace Plan
variable (p₀ : Plan S c ε η J B)
include p₀

theorem sub (d : I ⊆ S.M) : Plan (S.within I d) c ε η J B :=
  ⟨p₀.toBoard.sub d,fun _ m _ l => p₀.jump _ (d m) _ (d l),
    fun _ m _ l => p₀.apart _ (d m) _ (d l)⟩

theorem shift (O : R3) : Plan (S.inUnits O one_pos) c ε η J B := by
  let T := S.inUnits O one_pos
  have r (i) : T.r i = S.r i := div_one _
  have g (i) : Guard.band T i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Plan T c ε η J B
  refine ⟨p₀.toBoard.shift O,p₀.jump,?_⟩
  intro i mi j mj e
  rw [g,g]
  intro u x hx h
  rw [r,Guard.normal_shift,Guard.normal_shift,Bundle.translated_foot,
    Bundle.translated_foot,sub_sub_sub_cancel_right]
  exact p₀.apart _ mi _ mj e u _ hx h

end Plan

end
end Voronoi.Stations
