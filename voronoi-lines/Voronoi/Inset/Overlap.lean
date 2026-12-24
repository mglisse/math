import Voronoi.Inset.Stamp

/-!
# Reusing the graph test at the fine nodes
-/

namespace Voronoi.Inset

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
{I : Finset (Finset S.label)}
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
variable {name : Finset S.label → ℕ}
open Pointer Beacon
open Glint
variable {c₀ : Compass.Settings p}
variable {κ : Type} {key : Finset S.label → κ}

namespace Names
variable (a : Names s I key)
include a

theorem test : Compass.Test (s:=s) I s.fine (fun i j => key i = key j) := by
  refine ⟨a.mem,fun _ m => (Compass.fine s (a.mem m)).trans
    ((s.short_travel (a.mem m)).1.trans (s.short_travel (a.mem m)).2),?_,?_⟩
  · intro i mi j mj _ _ b _ _
    exact a.advance mi mj b.pair b.add b.high
  intro i mi j mj k mk b d
  rw [max_eq_left (Compass.fine s (a.mem mi)),Dial.base f (a.mem mi)]
  have l := (a.rise mi mj b.pair b.add b.high).2
  have t := (a.rise mj mk d.pair d.add d.high).2
  linarith only [l,t,Compass.fine s (a.mem mj),f.pt (a.mem mi),
    (s.short_travel (a.mem mj)).1,(s.short_travel (a.mem mj)).2]

theorem recurring (c : Compass.Settings p) (o : Branches.Traversal w) :
    Recurs I (w ∘ s.fine) f.R.short key c.length (c.cost (levels S.n)) := by
  intro E A m u v t
  exact Compass.select c o a.test m u (fun i j e => a.share (m ..) (m ..) (v i j e))
    t (fun i j _ e => v i j e)

end Names

end
end Voronoi.Inset
