import Voronoi.Gate.Provision

/-!
# The pair support of a list of records
-/

namespace Voronoi.Batch

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

theorem left {α ι β : Type} (I : Finset ι) (e : ι → α × α) (k : ι → β) :
    (I.image e).card ≤ units I e k :=
  Knows.card (f:=fun i => (e i,k i)) (g:=e) fun _ _ _ _ a => (Prod.mk.inj a).1

theorem measure (b : Gate.Bundle s I K₀ n) : f.R.width I ≤ K₀*3 := by
  have t := (left _ _ _).trans (b.long true)
  have w := (left _ _ _).trans (b.long false)
  rcases b.supply with ⟨_,v⟩|⟨_,q,_,v⟩ <;>
    exact (Nat.add_le_add (Nat.add_le_add ((left _ _ _).trans v) w) t).trans_eq (by ring)

theorem support_le (b : Gate.Bundle s I K₀ n) : (support I).card ≤ K₀*3 :=
  (f.roles.support_le b.sub).trans (measure b)

end
end Voronoi.Batch
