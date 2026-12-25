import Voronoi.TravelTest.Rates

/-!
# Travel density at the actual sample size
-/

namespace Voronoi.TravelTest

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h k B : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {V : ℕ → Motion χ} {E : Finset (S.label × S.label)}

open Tier Towers

def Checks (χ : Option ℕ) (f g : ℕ → ℕ) :=
  ∀ q (S : Sample R3 χ) T U F, Rows S T U F (f (levels S.n)) →
    Sparse univ F q (g (levels S.n))

theorem checks (p : MotionBound.Profile V) :
    ∃ f g, Rate .height 0 f ∧ Rate .height 1 g ∧ Checks χ f g := by
  obtain ⟨B,pack⟩ := Spatial.packing (R3 × ℝ) 201000000
  obtain ⟨m,paths⟩ := LinearSlice.finite_paths
  exact ⟨_,_,layers p m,fees p B m,fun _ S _ _ _ =>
    sparse (V (levels S.n)) pack paths⟩

theorem travel (χ : Option ℕ) :
    ∃ f g, Rate .height 0 f ∧ Rate .height 1 g ∧ Checks χ f g := by
  obtain ⟨_,p⟩ := MotionBound.motion χ
  exact checks p

end
end Voronoi.TravelTest
