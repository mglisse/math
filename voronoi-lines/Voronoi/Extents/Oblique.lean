import Voronoi.Extents.Last
import Voronoi.Tilted.Count

/-!
# Splitting off small length ratios and large chords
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

open Tilted

theorem oblique (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Tier.Rate .height 2 f ∧ ∀ n : ℕ, 1 ≤ n →
      Guard.Pays (χ:=χ) (Flight.Framed (Tilted.Rule n) c J) (fun l => Tilted.fee n*f l) := by
  obtain ⟨f,s,y⟩ := last pv pz p
  obtain ⟨g,b,z⟩ := SoftTests.count (μ:=.height) (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨u,d,v⟩ := Scale.few
  refine ⟨_,(Tier.Rate.const 4).mul (b.add (d.add s)),?_⟩
  intro n k S h
  have w : Guard.Pays (χ:=χ) (Reduced (2*n+100)) (fun l => Tilted.fee n*u l) :=
    fun T e => v T (Tilted.fee n) ⟨2*n+100,rfl,e⟩
  have a₀ : Guard.Pays (χ:=χ) (Soft.Eligible 4) (fun l => Tilted.fee n*g l) :=
    fun T e => (z T e).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (fee_pos n)))
  have bound : Guard.Pays (χ:=χ) (Flight.Framed (Tilted.Rule n) c J)
      (fun l => 4*(Tilted.fee n*g l+(Tilted.fee n*u l+Tilted.fee n*f l))) :=
    (a₀.either (w.either (y n k))).layers (fun _ => 4) (fun _ => Tilted.partition)
  exact (bound S h).trans_eq (by ring)

end
end Voronoi.Extents
