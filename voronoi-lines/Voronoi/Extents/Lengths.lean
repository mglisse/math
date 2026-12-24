import Voronoi.Extents.Price
import Voronoi.Lengths.Count

/-!
# The length condition in a frame
-/

namespace Voronoi.Extents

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

open Lengths

theorem framed (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p : Rising.Units P c ε η J 1) (tiny : ceiling 6*c ≤ 1) :
    ∃ f, Tier.Rate .height 2 f ∧ ∀ n : ℕ,
      Guard.Pays (χ:=χ) (Flight.Framed (Lengths.Rule n) c J) (fun l => Lengths.fee n*f l) := by
  obtain ⟨f,s,y⟩ := bound pv pz p
  obtain ⟨g,b,z⟩ := SoftTests.count (μ:=.height) (by norm_num [threshold] : (1:ℝ) ≤ threshold)
  obtain ⟨u,d,v⟩ := Scale.few
  have t := (Tier.Rate.const 16).mul d
  refine ⟨_,(Tier.Rate.const 4).mul (b.add (t.add s)),?_⟩
  intro n S h
  have w : Guard.Pays (χ:=χ) (Reduced (2*sufficient n+100)) (fun l => Lengths.fee n*(16*u l)) := by
    intro T e
    have a₀ := v T (Tilted.fee (sufficient n)) ⟨_,rfl,e⟩
    refine a₀.trans (Nat.mul_le_mul_left _ ?_)
    dsimp only
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (first _)
  have a₀ : Guard.Pays (χ:=χ) (Soft.Eligible threshold) (fun l => Lengths.fee n*g l) :=
    fun T e => (z T e).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (fee_pos n)))
  have v₀ : Guard.Pays (χ:=χ) (Flight.Framed (Lengths.Rule n) c J)
      (fun l => 4*(Lengths.fee n*g l+(Lengths.fee n*(16*u l)+Lengths.fee n*f l))) :=
    (a₀.either (w.either (y n))).layers (fun _ => 4) (fun _ h => Lengths.partition h p.narrow tiny)
  exact (v₀ S h).trans_eq (by ring)

end
end Voronoi.Extents
