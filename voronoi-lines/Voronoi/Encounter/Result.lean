import Voronoi.Encounter.Interval
import Voronoi.Batch.Groups

/-!
# What remains to count in the two scalar ranges
-/

namespace Voronoi.Encounter

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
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
open Scalar
variable {q : Finset S.label → ℤ}
open Voyage

variable {b₁ C₁ : ℕ}

def Low (p : Plot.Parameters χ) (h b₁ C₁ : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
    {b ε K₀ n}, levels S.n = h → Clock s I .low b ε K₀ n →
    ∀ e, (rows s I .low b (Guard.band S)).Test (some e) b₁ C₁

def Second (p : Plot.Parameters χ) (m h b₁ C₁ : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
    {b ε K₀ n}, levels S.n = h → Notches.Family s I b ε K₀ n m →
    ∀ e, (rows s I .middle b (Notches.tick f)).Test (some e) b₁ C₁

def First (p : Plot.Parameters χ) (m h b₁ C₁ L₀ : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
    {b ε K₀ n}, levels S.n = h → Notches.Family s I b ε K₀ n m → Notches.Chosen f I →
    Sight.Select I L₀ (fun J => Tape.First s J K₀ b₁ C₁)

theorem low (l : Low p h b₁ C₁) (n r : ℕ) :
    Goal p .low h n (Tape.price b₁ r h C₁ n * Scalar.colors) := by
  intro S f s eq I K₀ c
  rw [←mul_assoc]
  refine Tape.transfer (s:=s) c.mem eq c.band ?_ r
  apply (Scalar.select c (by decide)).map
  rintro J _ _ ⟨_,_,a⟩
  exact a.second (l eq a)

theorem mid (x : First p m h b₁ C₁ L₀) (y : Second p m h b₁ C₁) (n r : ℕ) :
    Goal p .middle h n ((1+Tape.price b₁ r h C₁ n*L₀)*Tape.price b₁ r h C₁ n*
      Notches.colors m*Scalar.colors) := by
  intro S f s eq I K₀ c
  rw [←mul_assoc]
  apply (Scalar.select c (by decide)).pay
  rintro J _ _ ⟨_,_,a⟩
  rw [←mul_assoc]
  apply (Notches.select a m).pay
  intro L _ _ w
  exact count w eq (fun _ z t => x eq (w.sub z) t) (y eq w) r

end
end Voronoi.Encounter
