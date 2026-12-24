import Voronoi.Pupil.Select

/-!
# A key fixes the band and lies in all its angular cells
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

def Along (f : Model S p) (I : Finset (Finset S.label))
    (g : Canopy.Net R3) (r : Finset S.label → β₁) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → f.R.short i = f.R.short j → r i = r j →
    ∃ U : g.Cell, cube g f i ≤ U ∧ cube g f j ≤ U

namespace Keys
variable (c : Keys f I J₁ rep)
include c

theorem sub {J} (j : J ⊆ I) : Keys f J J₁ rep :=
  ⟨c.subset,fun i x => c.here i (j x),fun i x => c.pair i (j x),fun i x => c.band i (j x),
    fun i x => c.near i (j x),fun i x => c.place i (j x)⟩

theorem paid : units I f.R.short rep ≤ J₁.card := by
  refine le_trans (Lanes.store (f:=rep) ?_) (card_le_card ?_)
  · intro i x j y w
    exact Prod.ext ((c.pair _ x).symm.trans ((congrArg f.R.short w).trans (c.pair _ y))) w
  exact image_subset_iff.mpr c.here

theorem known (mi : i ∈ I) (mj : j ∈ I) (t : rep i = rep j) :
    Guard.band S i = Guard.band S j :=
  (c.band i mi).symm.trans ((congrArg (Guard.band S) t).trans (c.band j mj))

theorem distance (mi : i ∈ I) (mj : j ∈ I) (t : rep i = rep j) :
    10^18 * delta f false i j ≤ 2*(theta f i + theta f j) := by
  have v := c.near i mi
  rw [t] at v
  have h := Encounter.triangle f false i j (rep j)
  rw [Dial.flip f false i (rep j),Dial.flip f false j (rep j)] at h
  linarith only [v,c.near j mj,h]

theorem cell (y : Grid f I (pole f false ∘ rep) g m) (mi : i ∈ I) :
    cube g f i ≤ leaf g f (rep i) := by
  apply y.pad mi (y.cells.refmem _ mi)
  change dist (pole f false (rep i)) _ ≤ _
  rw [dist_eq_norm]
  have z := c.near i mi
  unfold delta at z
  linarith only [z,tp f (y.mem mi)]

theorem along (y : Grid f I (pole f false ∘ rep) g m) : Along f I g rep := by
  intro i mi j mj _ t
  exact ⟨_,c.cell y mi,by rw [t]; exact c.cell y mj⟩

end Keys

end
end Voronoi.Pupil
