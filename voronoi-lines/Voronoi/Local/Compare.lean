import Voronoi.Local.Sizes

/-!
# Two reported cells holding both pins
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

namespace Offers
variable (v : Offers P S c ε η J δ a t C₀ r₀ I root n F₀ o w p)
include v

theorem smaller (mi : i ∈ F₀) (mj : j ∈ F₀) (e : w i < w j) :
    row S (o i) < row S (o j) := by
  rcases v.kind with h|h
  · rw [(h _ mi).2.1,(h _ mj).2.1] at e
    linarith only [e]
  rwa [← (h _ mi).2.1,← (h _ mj).2.1]

theorem different (mi : i ∈ F₀) (mj : j ∈ F₀)
    (hx : x ∈ i) (hy : y ∈ j) (u : S.Q i x ∈ C₀ (o j)) (b : S.Q j y ∈ C₀ (o i))
    (e : w i < w j) : r₀ (root i) ≠ r₀ (root j) := by
  intro eq
  have g := v.smaller mi mj e
  rcases v.kind with h|h
  · have l := (v.offer _ mi).lower.trans g.le
    have d := v.cells.nested _ (v.source mi) _ (v.place mj)
      (v.cells.mem _ (v.source mi) _ hx) u l
    exact g.not_ge ((h i mi).2.2.2 _ ⟨v.place mj,d,eq.trans (v.offer _ mj).level,l⟩)
  have f := eq.symm.trans (v.offer _ mi).level
  have lt := f.symm.trans_lt (v.higher (v.sub mj) (h _ mj).1)
  have y₀ := v.cells.mem _ (v.source mj) _ hy
  have cost := v.layers.apart (v.source mj) (v.place mi) y₀ b lt
  have l : row S j ≤ row S (o i) := by
    linarith only [v.limit (v.source mj) (v.place mi) cost,(limits (v.source mj)).1,
      v.toOrdinary.le (v.source mj),pos S j]
  have sub := v.cells.nested _ (v.source mj) _ (v.place mi) y₀ b l
  exact g.not_ge ((h j mj).2.2.2 _ ⟨v.place mi,sub,f,l⟩)

theorem jump_to (mi : i ∈ F₀) (mj : j ∈ F₀)
    (hx : x ∈ i) (hy : y ∈ j) (b : S.Q j y ∈ C₀ (o i))
    (lt : r₀ (root j) < r₀ (root i)) :
    stepsize S t J δ (root i) (root j) ∧ stepsize S t J δ (root i) (o j) := by
  have a₀ := v.layers.bridge _ (v.base mi) _ (v.base mj) _ (v.place mi)
    (v.anchor mi hx) (v.own mi hx) b (v.anchor mj hy) (v.start mi) lt
  exact ⟨a₀,v.layers.bridge _ (v.base mi) _ (v.place mj) _ (v.place mi)
    (v.anchor mi hx) (v.own mi hx) b (v.own mj hy) (v.start mi)
    ((v.offer _ mj).level.symm.trans_lt lt)⟩

theorem ordering (mi : i ∈ F₀) (mj : j ∈ F₀)
    (hx : x ∈ i) (hy : y ∈ j) (u : S.Q i x ∈ C₀ (o j)) (b : S.Q j y ∈ C₀ (o i))
    (e : 2*w i ≤ w j) :
    stepsize S t J δ (root i) (root j) ∧ C₀ i ⊆ C₀ (root j) ∧ r₀ (root j) < r₀ (root i) := by
  rcases (v.different mi mj hx hy u b (by linarith only [e,v.ps mi])).lt_or_gt with z|z
  · have d := (v.jump_to mj mi hy hx u z).2
    linarith only [v.limit (v.base mj) (v.place mi) d,(v.sizes mi).1,
      v.duration mj,v.ps mi,e]
  have d := (v.jump_to mi mj hx hy b z).1
  have l : row S (o i) ≤ row S (root j) := by
    linarith only [v.limit (v.base mi) (v.base mj) d,(v.sizes mi).1,
      v.duration mi,v.ps mi]
  exact ⟨d,(v.offer _ mi).sub.trans (v.cells.nested _ (v.place mi) _ (v.base mj) b
    (v.anchor mj hy) l),z⟩

end Offers

end
end Voronoi.Local
