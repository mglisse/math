import Voronoi.Pupil.Locate

/-!
# Both angular counts conditional on graph tests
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

variable {b₁ C₁ : ℕ}

theorem Team.first (c : Team s I b ε n m L₀ g q r a) (x : Chosen f I)
    (cost : units I f.R.short r ≤ 2*L₀) (test : ∀ o, (plan s I r a).Test o b₁ C₁) :
    Tape.First s I (2*L₀) b₁ C₁ :=
  ⟨_,plan s I r a,c.long.paid cost le_rfl,c.once x,test⟩

theorem Team.second (c : Team s I b ε n m L₀ g q rep a) (x : Keys f I J₁ rep)
    (test : ∀ e, (plan s I rep a).Test (some e) b₁ C₁) :
    Tape.Second s I (2*L₀ + J₁.card) b₁ C₁ :=
  ⟨_,plan s I rep a,c.long.paid (x.paid.trans (Nat.le_add_left ..)) (Nat.le_add_right ..),
    x.knownPlan s a,c.ready x,test⟩

def LongTest (p : Plot.Parameters χ) (m h b₁ C₁ : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
    {b ε n L₀} {g : Canopy.Net R3} {q : Finset S.label → R3} {β₁ : Type}
    {r : Finset S.label → β₁} {a : Bool → Finset S.label → Tag g}, levels S.n = h →
      Team s I b ε n m L₀ g q r a → ∀ e, (plan s I r a).Test (some e) b₁ C₁

theorem second (v : LongTest p m h b₁ C₁) (eq : levels S.n = h)
    (c : Batch.Data f I .stable n) (y : Setting f I .stable b ε)
    (x : Keys f I J₁ rep) (z : Grid f I (pole f false ∘ rep) g m)
    (l : Long s I g a L₀) : Tape.Second s I (2*L₀ + J₁.card) b₁ C₁ :=
  (team c y x z l).second x (v eq (team c y x z l))

end
end Voronoi.Pupil
