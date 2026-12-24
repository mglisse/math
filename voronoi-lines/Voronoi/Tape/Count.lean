import Voronoi.Tape.Last

/-!
# Keeping a short record and an optional angular name on each long pair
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

abbrev Row (s : Scene f) (β γ : Type) := (S.label × S.label) × (β ⊕ s.Cell × γ)

def put (s : Scene f) (q : Finset S.label → β₁) (a : Bool → Finset S.label → γ₁) :
    Suffix.Role → Finset S.label → Row s β₁ γ₁
  | none, i => (f.R.short i,.inl (q i))
  | some e, i => (f.R.long e i,.inr (s.coarse i,a e i))

def plan (s : Scene f) (I : Finset (Finset S.label)) (q : Finset S.label → β₁)
    (a : Bool → Finset S.label → γ₁) (time : Finset S.label → ℕ) (scalar : Bool) :
    Plan s I (Row s β₁ γ₁) where
  name := put s q a
  scalar := scalar
  time := time
  know := by
    intro o i _ j _ h
    cases o <;> exact congrArg Prod.fst h
  coarse := fun _ _ _ _ _ h => congrArg Prod.fst (Sum.inr.inj (congrArg Prod.snd h))

variable {q : Finset S.label → β₁} {a : Bool → Finset S.label → γ₁}

theorem put_short : put s q a none i = put s q a none j ↔ f.R.short i = f.R.short j ∧
    q i = q j := by simp [put]

theorem put_long : put s q a (some e) i = put s q a (some e) j ↔
    f.R.long e i = f.R.long e j ∧ s.coarse i = s.coarse j ∧ a e i = a e j := by simp [put]

end
end Voronoi.Tape
