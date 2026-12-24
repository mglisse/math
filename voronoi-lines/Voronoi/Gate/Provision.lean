import Voronoi.Gate.Goal
import Voronoi.Interleave.Uniform

/-!
# The freedom to choose absolute constants before the spatial reduction
-/

namespace Voronoi.Gate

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

theorem prepare (P : Angles χ) (E : ℝ) (d : ℤ) :
    ∃ p : Plot.Parameters χ, p.angles = P ∧ E ≤ p.J ∧
      E * p.c ≤ 1 ∧ d ≤ p.depth := by
  let L : ℝ := max (10^16) E
  obtain ⟨c,ε,η,J,b,l,t⟩ := Needle.units P
    ((by norm_num : (1:ℝ) ≤ 10^16).trans (show (10:ℝ)^16 ≤ L from le_max_left ..))
  exact ⟨⟨P,c,J,ε,η,b,(le_max_left ..).trans l,max (10^30) d,le_max_left ..⟩,rfl,
    (le_max_right ..).trans l,(mul_le_mul_of_nonneg_right (le_max_right ..) b.pos.le).trans t,
    le_max_right ..⟩

theorem sufficient (χ : Option ℕ) (r : ℕ)
    (test : ∀ P : Angles χ, ∃ p : Plot.Parameters χ, p.angles = P ∧ Enough p r) :
    Guard.Bound (χ:=χ) Needle.Three (Agreement.Bound r) := by
  obtain ⟨P,pz⟩ := Interleave.angles χ
  obtain ⟨V,pv⟩ := Interleave.motion χ r
  obtain ⟨p,rfl,z⟩ := test P
  exact result V pv (pz _) z

end
end Voronoi.Gate
