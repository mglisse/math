import Voronoi.Reeds.Length

/-!
# Multiplicity on physical short pairs in the scalar test
-/

namespace Voronoi.Reeds

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Pitch
variable {q₂ : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}
variable {ι : Type} {M : ℕ} {E₀ : Finset (ι × ι)} {L₁ : ι → S.label} {names : ι × ι → Tape.Row s ℕ Unit}
variable {ref : ι → I} {r₀ : Fin h → ι × ι → I} {V₀ : Finset (ι × ι)} {u v : Fin h}
variable {a₀ c₀ : ι × ι} {o₀ : Suffix.Role}
variable {w : Fin h} {l₁ l₂ : Fin h → ℝ}
open Rail Timeline
variable {v₁ v₂ v₃ : Fin h}

namespace View
variable (t : View s I b ε K₀ n m q₂ S₀ E₀ L₁ r₀ M c)
include t

theorem price (l : u < v₁) (o : v₁ < v₂) (r : v₂ < v₃) :
    Medians.Multiplicity E₀ L₁ M := by
  suffices Medians.Multiplicity E₀ L₁ (M*1) by rwa [Nat.mul_one] at this
  apply t.rows.count (u:=u)
  apply Tines.single
  intro A p C q z
  exact le_antisymm (le_of_not_gt (t.unique l o r q p z.symm))
    (le_of_not_gt (t.unique l o r p q z))

theorem count (d : 4 ≤ h) :
    Medians.Multiplicity E₀ L₁ M :=
  t.price (u:=⟨0,by omega⟩) (v₁:=⟨1,by omega⟩) (v₂:=⟨2,by omega⟩)
    (v₃:=⟨3,by omega⟩) (by exact Nat.zero_lt_succ _) (by exact Nat.lt_succ_self 1)
    (by exact Nat.lt_succ_self 2)

end View

end
end Voronoi.Reeds
