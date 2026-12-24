import Voronoi.Voyage.Low

/-!
# Using the destination cell for rows and keys in the two larger ranges
-/

namespace Voronoi.Voyage

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
variable {β₁ : Type} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I} {hard : Prop}
variable {d₀ : Finset S.label → ℝ}

/-- The distance allowance comes entirely from the destination. -/
def Close (f : Model S p) (i j : Finset S.label) :=
  ∀ e, 8 * dist (point f e i) (point f e j) ≤ S.d j

def Near (a : Tape.Plan s I β₁) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → a.name none i = a.name none j → Close f i j

theorem close (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M) (v : Close f i j)
    (e) : Link s.net f.pos (point f e) i j (s.coarse j).radius := by
  have t : 8 * dist (f.pos i) (f.pos j) ≤ S.d j := v false
  have a : dist (f.pos i) (f.pos j) ≤ Ticks.pow16 (s.W j)/8 := by
    rw [←s.basic mj]
    linarith only [t,s.scale mj]
  have z : s.coarse j ≤ s.net.leaf (f.pos i) :=
    (s.cells.padded _ mj _ (s.member mi) a).le.trans (s.net.contains ..)
  refine ⟨?_,offset s mj e,s.coarse j,le_rfl,z,s.contains ..⟩
  have u := Dial.difference f e j
  rw [dist_comm] at u
  linarith only [t,s.scale mj,(s.coarse j).pos,v e,Dial.short f mj,u,
    dist_triangle (f.pos i) (f.pos j) (point f e i),
    dist_triangle_right (f.pos j) (point f e i) (point f e j)]

theorem Near.link (q : Near a₁) (sub : I ⊆ S.M) (mi : i ∈ I) (mj : j ∈ I)
    {o : Option Bool} (a : a₁.name o i = a₁.name o j) (e) :
    Link s.net f.pos (point f e) i j (s.coarse j).radius := by
  cases o
  · exact close s (sub mi) (sub mj) (q mi mj a) e
  exact coarse (sub mi) (sub mj) (a₁.coarse mi mj a) e

theorem Near.paid (q : Near a₁) (sub : I ⊆ S.M)
    (y : a₁.board.near e x₀ y₀) (c : 10^21 * (s.coarse y₀.val).radius ≤ D) :
    Paid s e x₀.val y₀.val D := by
  rcases y with r|r
  · exact ⟨_,q.link sub x₀.property y₀.property (o:=none) r e,c⟩
  exact ⟨_,q.link sub x₀.property y₀.property (o:=some e) r e,c⟩

end
end Voronoi.Voyage
