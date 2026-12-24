import Voronoi.Scale.Framed
import Voronoi.Powers.Count

/-!
# Uniform dependence on the number of classes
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

theorem uniform :
    ∃ f, Tier.Rate .height 2 f ∧ ∀ (S : Sample R3 χ) p, Cost p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨V,pv⟩ := Current.motion_for .height χ
  obtain ⟨P,pz⟩ := Current.angles_for .height χ
  obtain ⟨c,ε,η,J,d⟩ := Rising.units P (le_refl 1)
  obtain ⟨f,s,y⟩ := framed pv pz d
  obtain ⟨B,u,b,r⟩ := Ratios.framed pv pz d.toSetup
  refine ⟨_,(Tier.Rate.const 2).mul (((Tier.Rate.const B).mul s).add b),?_⟩
  rintro S _ ⟨m,rfl,h⟩
  have g : Guard.Pays (χ:=χ) (Flight.Framed (Law m) c J) (fun l => (m+1)*f l) := fun T => y T m
  have z := r (stable m) g S h
  refine z.trans (Nat.mul_le_mul_left _ ?_)
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left (u (levels S.n)) (by omega : 0 < m+1)) _)).trans_eq (by ring)

end
end Voronoi.Scale
