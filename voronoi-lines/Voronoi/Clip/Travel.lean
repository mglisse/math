import Voronoi.Clip.Table

/-!
# The spare observation on the smallest row controls all positions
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

namespace Table
variable (t : Table s I g U₀ rep E₀ L₁ r₀ M c)
include t

theorem travel (p : a₀ ∈ E₀) (q : c₀ ∈ E₀)
    (z : Tines.labels L₁ a₀ = Tines.labels L₁ c₀) (l : u < w) (r : v < w) :
    dist (f.pos (r₀ u a₀).val) (f.pos (r₀ v c₀).val) ≤
      10^11*size s rep r₀ u a₀ + 4*f.len (r₀ v c₀).val := by
  have x := t.fixed w _ p
  have y := (t.fixed v _ q).good
  have h := x.travel y.mem y.big (t.rows.common p q z w v)
    (by linarith only [t.gap r q p,y.pos])
  have d : dist (f.pos (r₀ w a₀).val) (f.pos (r₀ u a₀).val) ≤
      36*size s rep r₀ u a₀ :=
    t.data.move (r₀ w a₀).property (r₀ u a₀).property (t.rows.fixed p w u) false
  linarith only [h,d,t.reach p l,x.good.cost,
    dist_triangle_left (f.pos (r₀ u a₀).val) (f.pos (r₀ v c₀).val) (f.pos (r₀ w a₀).val)]

theorem short (p : a₀ ∈ E₀) (q : c₀ ∈ E₀)
    (z : Tines.labels L₁ a₀ = Tines.labels L₁ c₀) (l : u < w) (r : v < w)
    (y : Flank.Chosen f false c (r₀ u a₀).val (r₀ v c₀).val) :
    f.len (r₀ v c₀).val ≤ 10^108*size s rep r₀ u a₀ ∧
    dist (f.pos (r₀ v c₀).val) (f.pos (r₀ u a₀).val) ≤ 10^110*size s rep r₀ u a₀ := by
  have x := (t.fixed u _ p).good
  have a := (t.fixed v _ q).good
  have h := t.travel p q z l r
  have d : f.len (r₀ u a₀).val ≤ 16*size s rep r₀ u a₀ :=
    (t.data.length (r₀ u a₀).property).le
  have k := Flank.same x a s.signed.caps (t.rows.common p q z u v) y d
    (by linarith only [d,h,f.pl x.mem,f.pl a.mem])
  refine ⟨k,?_⟩
  rw [dist_comm]
  linarith only [k,h,f.pl a.mem]

end Table

end
end Voronoi.Clip
