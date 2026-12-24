import Voronoi.Notches.Shift

/-!
# A finite residue for arbitrary integer levels
-/

namespace Voronoi.Notches

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
variable {q : Finset S.label → ℤ}

def shade (m : ℕ) (u : ℤ) : Fin (m+1) :=
  ⟨(u%(m+1:ℤ)).toNat,by have := Int.emod_lt_of_pos u (by omega : (0:ℤ) < m+1); omega⟩

theorem jump (a : shade m j₀ = shade m j₁) (l : j₀ < j₁) :
    (m:ℤ)+j₀ < j₁ := by
  have t := congrArg Fin.val a
  change (j₀%(m+1:ℤ)).toNat = (j₁%(m+1:ℤ)).toNat at t
  have x := Int.emod_nonneg j₀ (by omega : (m+1:ℤ) ≠ 0)
  have y := Int.emod_nonneg j₁ (by omega : (m+1:ℤ) ≠ 0)
  have v : j₀ ≡ j₁ [ZMOD (m+1:ℤ)] := show j₀%(m+1:ℤ) = j₁%(m+1:ℤ) by omega
  have := Int.le_of_dvd (sub_pos.mpr l) v.dvd
  omega

theorem scale (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : shade m (tick f i) = shade m (tick f j)) (l : tick f i < tick f j) :
    Ticks.pow16 m * normed f i < normed f j :=
  Ticks.gap (np f mi) (np f mj) (jump a l)

end
end Voronoi.Notches
