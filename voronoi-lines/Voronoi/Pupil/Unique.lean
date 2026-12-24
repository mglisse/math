import Voronoi.Pupil.Equal

/-!
# Separation and uniqueness in the first count
-/

namespace Voronoi.Pupil

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Pointer
variable {q : Finset S.label → R3} {A₁ A₂ : g.Cell}
variable {x₀ y₀ z₀ : ↥I} {R₁ : ↥I → ↥I → Prop}
variable {β₁ γ₁ : Type} {row : Finset S.label → β₁} {tag : Finset S.label → γ₁}
open Iris
variable {rep : Finset S.label → Finset S.label}
variable {a : Bool → Finset S.label → Tag g} {r : Finset S.label → β₁}

theorem Chosen.decrease (w : Chosen f I) (c : Batch.Data f I .stable n)
    (mi : i ∈ I) (mj : j ∈ I) (v : f.R.short i = f.R.short j) (d : i ≠ j)
    (u : 10^19 * delta f false i j ≤ theta f i) :
    Guard.band S j < Guard.band S i := by
  refine lt_of_le_of_ne (Notches.stable c mi mj v
    (by linarith only [u,tp f (c.mem mi)])).order ?_
  intro h
  linarith only [u,w mi mj v h.symm d,tp f (c.mem mi),tp f (c.mem mj)]

theorem Chosen.separation (w : Chosen f I) (c : Batch.Data f I .stable n)
    (mi : i ∈ I) (mj : j ∈ I) (v : f.R.short i = f.R.short j) (d : i ≠ j) :
    theta f i < 10^19 * delta f false i j ∨ theta f j < 10^19 * delta f false i j := by
  by_contra! h
  exact (w.decrease c mi mj v d h.1).not_ge
    (w.decrease c mj mi v.symm d.symm (by rw [Dial.flip]; exact h.2)).le

theorem Team.once (c : Team s I b ε n m L₀ g q r a) (w : Chosen f I) :
    (plan s I r a).Once := by
  intro i mi j mj h t
  have v := c.equal mi mj h t
  by_contra d
  rcases w.separation c.toData mi mj (short.mp h).1 d with x|x
  · linarith only [x,c.grid.fine mi mj v,tp f (c.mem mi)]
  rw [Dial.flip] at x
  linarith only [x,c.grid.fine mj mi v.symm,tp f (c.mem mj)]

end
end Voronoi.Pupil
