import Voronoi.Scale.Uniform
import Voronoi.Powers.Tally

/-!
# Combining the possible contact orders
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

theorem blend :
    ∃ f, Tier.Rate .height 2 f ∧ ∀ m, Guard.Pays (χ:=χ) (Mixed m) (fun l => (m+1)*f l) := by
  obtain ⟨f,s,y⟩ := uniform
  refine ⟨_,(Tier.Rate.const (2^(4*4))).mul s,?_⟩
  intro m S h
  have v : Guard.Pays (χ:=χ) (Law m) (fun l => (m+1)*f l) :=
    fun T t => y T _ ⟨m,rfl,t⟩
  exact (v.layers (fun _ => 2^(4*4)) (fun _ => parts) S h).trans_eq (by ring)

end
end Voronoi.Scale
