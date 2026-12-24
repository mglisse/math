import Voronoi.Condense.Restrict
import Voronoi.Views.Cover

/-!
# Taking a list of representatives for each row
-/

namespace Voronoi.Condense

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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer Beacon
open Glint
variable {k₁ : Finset S.label → Finset S.label} {t₁' : Finset S.label → R3}

variable {β₀ : Type} {row : Finset S.label → β₀}

def Covers (f : Model S p) (I : Finset (Finset S.label))
    (row : Finset S.label → β₀) (J : Finset (Finset S.label)) :=
  ∀ i ∈ I, ∃ j ∈ J, row j = row i ∧ theta f j ≤ theta f i ∧
    dist (pole f false j) (pole f false i) ≤ 10^31*theta f i

def Spread (f : Model S p) (I : Finset (Finset S.label)) (row : Finset S.label → β₀) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → row i = row j → i ≠ j → Apart f i j

theorem choose (f : Model S p) (m : I ⊆ S.M) (row : Finset S.label → β₀) :
    ∃ J ⊆ I, Spread f J row ∧ Covers f I row J := by
  obtain ⟨J,c,d,g⟩ := Views.greedy I row (pole f false) (fun i => 10^30*theta f i)
    (fun _ x => mul_nonneg (by norm_num) (tp f (m x)).le)
  refine ⟨J,c,?_,?_⟩
  · intro i mi j mj h u
    have z := d i mi j mj h u
    rw [dist_eq_norm] at z
    unfold Apart delta
    rcases max_choice (theta f i) (theta f j) with q|q <;> rw [q] <;>
      linarith only [z,tp f (m (c mi)),tp f (m (c mj))]
  intro i mi
  obtain ⟨j,y,b,r,t⟩ := g i mi
  exact ⟨j,y,b,by linarith only [r],by linarith only [t,tp f (m mi)]⟩

def Prepared (f : Model S p) (I : Finset (Finset S.label)) (row : Finset S.label → β₀) (n : ℕ) :=
  ∃ J ⊆ I, J.card ≤ n ∧ Covers f I row J

end
end Voronoi.Condense
