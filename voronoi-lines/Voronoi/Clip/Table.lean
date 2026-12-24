import Voronoi.Clip.Join

/-!
# The common angular path and transverse bound on each row
-/

namespace Voronoi.Clip

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Pitch
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {F₀ G₀ : s.Cell}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {name : ι × ι → β₁}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {v₁ v₂ v₃ : Fin h}

structure Table (s : Scene f) (I : Finset (Finset S.label))
    (g : Canopy.Net R3) (U₀ : Finset S.label → g.Cell) (rep : Finset S.label → Finset S.label)
    (E₀ : Finset (ι × ι)) (L₁ : ι → S.label) (r₀ : Fin h → ι × ι → I) (M : ℕ)
    (c : Frame R3) : Prop where
  data : Merger.Rows s I g U₀ rep
  rows : Tines.Rows f E₀ L₁ r₀ rep M
  fixed : ∀ i, ∀ A ∈ E₀, Fixed f (r₀ i A).val (ang f c (r₀ i A).val)
  angles : Vane.Table E₀ (Kite.angles f false c r₀)
  cross : ∀ i j, ∀ A ∈ E₀, ∀ B ∈ E₀, Iris.cube g f (r₀ i A).val ≤ U₀ (rep (r₀ j B).val)

def size (s : Scene f) (rep : Finset S.label → Finset S.label)
    (r₀ : Fin h → ι × ι → I) (i : Fin h) (A : ι × ι) :=
  Merger.scale s (rep (r₀ i A).val)

namespace Table
variable (t : Table s I g U₀ rep E₀ L₁ r₀ M c)
include t

theorem radius (p : a₀ ∈ E₀) (i j : Fin h) :
    size s rep r₀ i a₀ = size s rep r₀ j a₀ :=
  congrArg (Merger.scale s) (t.rows.fixed p i j)

theorem gap (l : u < v) (p : a₀ ∈ E₀) (q : c₀ ∈ E₀) :
    10^9*ang f c (r₀ u a₀).val ≤ ang f c (r₀ v c₀).val :=
  Pitch.gap t.angles l p q

theorem reach (p : a₀ ∈ E₀) (l : u < v) :
    allowance f (r₀ v a₀).val (slope f (r₀ v a₀).val (ang f c (r₀ v a₀).val)) ≤
      10^9*size s rep r₀ u a₀ := by
  have x := (t.fixed v _ p).good
  have y := (t.fixed u _ p).good
  have r := t.rows.fixed p v u
  have e := x.inside y.mem y.big (t.rows.row p v u) s.signed.caps
    (by linarith only [t.gap l p p,y.pos])
  have d : dist (f.pos (r₀ v a₀).val) (f.pos (r₀ u a₀).val) ≤
      36*size s rep r₀ u a₀ :=
    t.data.move (r₀ v a₀).property (r₀ u a₀).property r false
  have z := t.data.length (r₀ v a₀).property
  rw [r] at z
  unfold size at *
  linarith only [z,d,e,t.data.length (r₀ u a₀).property,f.pl x.mem]

end Table

end
end Voronoi.Clip
