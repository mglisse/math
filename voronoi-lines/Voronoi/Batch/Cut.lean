import Voronoi.Batch.Width

/-!
# A second use of the transverse estimate does not introduce a logarithm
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

def Refined (p : Plot.Parameters χ) (E : ℝ) (h n m : ℕ) :=
  ∀ {S : Sample R3 χ} {f : Model S p} (s : Scene f),
    levels S.n = h → Shelter.Clean f →
    ∀ I K₀, Gate.Bundle s I K₀ n → (∀ i ∈ I, Thin f E i) → I.card ≤ K₀*m

theorem cut (z : Refined p E h n m) (l : 2 ≤ E) (x : Guard.Pays (χ:=χ) (Soft.Eligible E) u) :
    Gate.Task p h n (3 * u h + m) := by
  intro S f s eq clean I K₀ b
  let U := I.filter (Soft.Large S E)
  let W := I.filter fun i => ¬Soft.Large S E i
  have y : U ⊆ I := filter_subset _ _
  have g : W ⊆ I := filter_subset _ _
  have r : U.card ≤ K₀*3*u h := by
    have e : Soft.Eligible E (S.within U (y.trans b.sub)) := by
      intro i mi
      have a := f.roles.three (b.sub (y mi))
      exact ⟨(mem_filter.mp mi).2,fun q => (by omega : False).elim⟩
    rw [← eq]
    have b₀ := support_le (b.subset y)
    exact (x _ e).trans (Nat.mul_le_mul_right _ b₀)
  have d := z s eq clean W K₀ (b.subset g)
    fun _ mi => thin (b.sub (g mi)) l (mem_filter.mp mi).2
  rw [mul_add,←mul_assoc]
  have sum : U.card + W.card = I.card := card_filter_add_card_filter_not _
  exact sum.symm.trans_le (Nat.add_le_add r d)

end
end Voronoi.Batch
