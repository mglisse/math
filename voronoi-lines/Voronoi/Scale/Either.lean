import Voronoi.Scale.Blend
import Voronoi.SoftTests.Count
import Voronoi.Powers.Tally

/-!
# Allowing a large chord
-/

namespace Voronoi.Scale

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}
open Precision ShortPairs Powers

theorem either :
    ∃ f, Tier.Rate .height 2 f ∧ ∀ m,
      Guard.Pays (χ:=χ) (fun S => Mixed m S ∨ Soft.Eligible 4 S) (fun l => (m+1)*f l) := by
  obtain ⟨f,s,y⟩ := blend
  obtain ⟨g,t,z⟩ := SoftTests.count (μ:=.height) (by norm_num : (1:ℝ) ≤ 4)
  refine ⟨_,s.add t,?_⟩
  intro m S h
  have alt : Guard.Pays (χ:=χ) (Soft.Eligible 4) (fun l => (m+1)*g l) :=
    fun T a => (z T a).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)))
  exact ((y m).either alt S h).trans_eq (by ring)

end
end Voronoi.Scale
