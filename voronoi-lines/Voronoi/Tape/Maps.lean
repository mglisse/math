import Voronoi.Tape.Count

/-!
# Charging the rows to their supplied names
-/

namespace Voronoi.Tape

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
open Batch Suffix
variable {zone : Zone} {b₁ C₁ D₂' : ℕ} {β₁ γ₁ τ : Type}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

theorem name_cost {α ι β γ : Type} {L : Finset ι} {e : ι → α × α} {q : ι → γ}
    {a : ι → β}
    (k : ∀ ⦃i⦄, i ∈ L → ∀ ⦃j⦄, j ∈ L → e i = e j → q i = q j → a i = a j) :
    (L.image a).card ≤ units L e q :=
  Knows.card (f:=fun i => (e i,q i)) (g:=a)
    fun _ m _ l y => k m l (Prod.mk.inj y).1 (Prod.mk.inj y).2

variable {q : Finset S.label → β₁} {a : Bool → Finset S.label → γ₁}
variable {time : Finset S.label → ℕ} {scalar : Bool}

theorem paid (short : units I f.R.short q ≤ K₀)
    (long : ∀ e, units I (f.R.long e) (fun i => (s.coarse i,a e i)) ≤ K₀) :
    (plan s I q a time scalar).Small K₀ := by
  intro o
  cases o with
  | none =>
    exact (name_cost (a:=put s q a none) (fun _ _ _ _ x y => put_short.mpr ⟨x,y⟩)).trans short
  | some e =>
    exact (name_cost (a:=put s q a (some e)) (fun _ _ _ _ x y => put_long.mpr ⟨x,Prod.mk.inj y⟩)).trans (long e)

theorem no_cost (l : ∀ e, units I (f.R.long e) s.coarse ≤ K₀) :
    ∀ e, units I (f.R.long e) (fun i => (s.coarse i,())) ≤ K₀ :=
  fun e => (Lanes.reduce (fun _ _ _ _ _ u => Prod.ext u rfl)).trans (l e)

end
end Voronoi.Tape
