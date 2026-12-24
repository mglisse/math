import Voronoi.Scalar.Floor

/-!
# Two finite residues separate the rounded endpoints
-/

namespace Voronoi.Scalar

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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

def paint (d τ : ℝ) : Fin 16 × Fin (10^44) :=
  (⟨(Ticks.tick d % 16).toNat,by omega⟩,
   ⟨(index d τ % 10^44).toNat,by norm_num; omega⟩)

theorem level (s : paint d τ = paint r θ) (u : Ticks.tick r ≤ Ticks.tick d+12)
    (v : Ticks.tick d ≤ Ticks.tick r+12) : Ticks.tick d = Ticks.tick r := by
  have t := congrArg Fin.val (Prod.mk.inj s).1
  simp only at t
  omega

theorem advance (s : paint d τ = paint r θ) (v : index d τ < index r θ) :
    (index d τ:ℝ) + 10^44 ≤ (index r θ:ℝ) := by
  have t := congrArg Fin.val (Prod.mk.inj s).2
  norm_num [paint] at t
  have l : index d τ + 10^44 ≤ index r θ := by norm_num; omega
  exact_mod_cast l

theorem apart (s : paint d τ = paint r θ) (a : Ticks.tick d = Ticks.tick r)
    (l : left d τ < left r θ) :
    left d τ + 10^40 * max d r ≤ left r θ := by
  have t : side r = side d := congrArg Ticks.pow16 a.symm
  have q : 0 < side d := Ticks.pos _
  have m : max d r ≤ 16 * side d := max_le (upper_side d).le (by rw [←t]; exact (upper_side r).le)
  unfold left at *
  rw [t] at l ⊢
  have y : index d τ < index r θ := by
    have : (index d τ:ℝ) < (index r θ:ℝ) := by
      linarith only [(mul_lt_mul_iff_left₀ q).mp l]
    exact_mod_cast this
  linarith only [mul_le_mul_of_nonneg_right (advance s y) q.le,m,q]

end
end Voronoi.Scalar
