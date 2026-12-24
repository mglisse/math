import Voronoi.Voyage.Stable

/-!
# Two coarse cells that contain one chosen point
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

theorem envelope (s : Scene f) (mi : i ∈ S.M) (mk : k ∈ S.M)
    (u : 8 * dist (f.pos k) (f.pos i) ≤ S.d i) : s.coarse i ≤ s.leaf k := by
  have a : dist (f.pos k) (f.pos i) ≤ Ticks.pow16 (s.W i)/8 := by
    rw [←s.basic mi]
    linarith only [u,s.scale mi]
  exact (s.cells.padded _ mi _ (s.member mk) a).le.trans (s.net.contains ..)

theorem cover (s : Scene f) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (mk : k ∈ S.M) (u : 8 * dist (f.pos k) (f.pos i) ≤ S.d i)
    (v : 8 * dist (f.pos k) (f.pos j) ≤ S.d j) (e) :
    Link s.net f.pos (point f e) i j (max (s.coarse i).radius (s.coarse j).radius) :=
  Link.of_nodes (z:=f.pos k)
    ((offset s mi e).trans (by gcongr; exact le_max_left ..))
    ((offset s mj e).trans (by gcongr; exact le_max_right ..))
    (A:=s.coarse i) (D:=s.coarse j) (s.contains ..) (s.contains ..)
    (le_max_left ..) (le_max_right ..) (envelope s mi mk u) (envelope s mj mk v)

theorem keys (sub : I ⊆ S.M) (v : a₁.Known)
    (y : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → a₁.name none i = a₁.name none j →
      ∃ k ∈ S.M, 8 * dist (f.pos k) (f.pos i) ≤ S.d i ∧
        8 * dist (f.pos k) (f.pos j) ≤ S.d j) : Pairwise a₁ := by
  intro i mi j mj h e
  obtain ⟨k,m,u,w⟩ := y mi mj h
  exact .inr ⟨v mi mj h,cover s (sub mi) (sub mj) m u w e⟩

end
end Voronoi.Voyage
