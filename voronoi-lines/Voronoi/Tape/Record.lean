import Voronoi.Tape.Maps

/-!
# Reusing a first count for the keys of the second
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

def First (s : Scene f) (J : Finset (Finset S.label)) (K b C : ℕ) :=
  ∃ (β : Type) (a : Plan s J β), a.Small K ∧ a.Once ∧ ∀ o, a.Test o b C

def Second (s : Scene f) (J : Finset (Finset S.label)) (K b C : ℕ) :=
  ∃ (β : Type) (a : Plan s J β), a.Small K ∧ a.Known ∧ a.Ready ∧
    ∀ e, a.Test (some e) b C

theorem transfer (sub : I ⊆ S.M) (eq : levels S.n = h)
    (l : f.R.Local I (Guard.band S) n)
    (w : Sight.Select I N (fun J => Second s J K₀ b₁ C₁)) (r : ℕ) :
    I.card ≤ K₀ * price b₁ r h C₁ n * N := by
  apply w.pay
  rintro J j _ ⟨_,a,m,z,u,g⟩
  exact a.second (j.trans sub) eq m z u (l.sub j) g r

theorem pair (sub : I ⊆ S.M) (eq : levels S.n = h)
    (l : f.R.Local I (Guard.band S) n) (j : J₁ ⊆ I)
    (x : Sight.Select J₁ B (fun J => First s J K₀ b₁ C₁))
    (w : Sight.Select I N (fun J => Second s J (K₀+J₁.card) b₁ C₁)) (r : ℕ) :
    I.card ≤ K₀ * ((1+price b₁ r h C₁ n*B)*price b₁ r h C₁ n*N) := by
  have t : J₁.card ≤ K₀ * price b₁ r h C₁ n * B := by
    apply x.pay
    rintro J y _ ⟨_,a,u,z,g⟩
    exact a.first (y.trans (j.trans sub)) eq u z g r n
  exact (transfer sub eq l w r).trans
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left t K₀))).trans_eq
      (by ring))

end
end Voronoi.Tape
