import Voronoi.Stations.Kept

/-!
# Using one comparison for both kinds of marks
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {F₀ : Finset (Finset S.label)} {r₀ : Finset S.label → Finset S.label}

namespace Kept
variable (d₀ : Kept S c ε η J δ a t g I root n) (l : F₀ ⊆ I)
include d₀ l

/-- Only the two table entries, spatial size and angular length,
depend on whether we are counting roots or borrowers. -/
theorem report (fit : ∀ i ∈ F₀, S.d i ≤ w i ∧ w i ≤ p i)
    (len : ∀ i ∈ F₀, (i = root i ∧ p i = t (root i)) ∨ (i ≠ root i ∧ p i = S.d (root i)))
    (ord : ∀ i ∈ F₀, ∀ j ∈ F₀, 2*w i ≤ w j → g (root i) < g (root j)) :
    ∃ B, Plan (S.within F₀ (l.trans d₀.inside)) c ε η J B ∧
      B.size = w ∧ B.diam = S.d ∘ root := by
  obtain ⟨b,hb⟩ := caps d₀.dir d₀.cap (by linarith only [d₀.choice,d₀.setup.pos])
  have prep (i) (mi : i ∈ F₀) (x) (hx : x ∈ i) :
      ∃ e : Bool, ∀ j ∈ F₀, x ∈ j → 10*‖S.Q j x-S.Q i x‖ ≤ S.d (root i) →
        Large (S.r i) (S.r j) (t (root i)) ‖normal S i x-normal S j x‖ →
        Turn S i j x (Angular.axes b e) (p i) := by
    obtain ⟨z,k⟩ := d₀.follows (l mi) hx
    obtain ⟨W,d⟩ := probe d₀.toGroup d₀.setup.tiny k.root z k.mem hx
    refine ⟨sense b ((S.L x).residual W),?_⟩
    intro j mj xj u v
    refine k.compare d hb d₀.toGroup (d₀.inside (l mj)) xj u v ?_
    exact (len _ mi).symm.imp (fun e => e.2.le) (fun e => ⟨e.1,e.2.le⟩)
  choose! code h using prep
  let B : Data S.label := ⟨w,S.d ∘ root,p,t ∘ root,code,b⟩
  have l₀ := l.trans d₀.inside
  have v := d₀.toGroup.sub l₀
  have u (i) (mi : i ∈ F₀) := d₀.mem (l mi)
  have z (i) (mi : i ∈ F₀) : S.d (root i) ≤ p i ∧ p i ≤ t (root i) := by
    have e := d₀.toOrdinary.le (u i mi)
    rcases len i mi with a₀|a₀
    · rw [a₀.2]
      exact ⟨e,le_rfl⟩
    rw [a₀.2]
    exact ⟨le_rfl,e⟩
  refine ⟨B,⟨⟨d₀.setup,d₀.large,v.dir,v.cap,⟨fun _ m => hb.direction _ (l₀ m),
      fun _ m => hb.near _ (l₀ m)⟩,v.bands,fun _ mi => (fit _ mi).1,
      fun _ mi => d₀.below_diam (l mi),fun _ mi => (fit _ mi).2,fun _ mi => (z _ mi).1,
      fun _ mi => (z _ mi).2,?_,?_⟩,?_,?_⟩,rfl,rfl⟩
  · intro i mi
    change 1000000000*S.d i ≤ p i
    rcases len i mi with e|e
    · rw [e.2,← e.1]
      exact d₀.toOrdinary.thin (l₀ mi)
    rw [e.2]
    exact d₀.thin_mark (l mi) e.1
  · intro i mi x hx j mj xj a₀ w₀
    have h₀ := h i mi x hx j mj xj a₀ w₀
    exact ⟨h₀.angle,h₀.amount⟩
  · intro i mi j mj a₀
    exact (d₀.gap (u i mi) (u j mj) (ord _ mi _ mj a₀)).trans
      (mul_le_of_le_one_left (S.positive_d _ (u j mj)).le (d₀.low.trans d₀.setup.hc))
  · intro i mi j mj a₀ eq x hx hy
    exact d₀.toOrdinary.apart d₀.toSelection (l mi) (l mj) (ord _ mi _ mj a₀) eq hx hy

end Kept

end
end Voronoi.Stations
