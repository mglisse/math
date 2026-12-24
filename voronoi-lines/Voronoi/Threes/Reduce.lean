import Voronoi.Threes.Filter

/-!
# Reducing arbitrary triples to the small-diameter case
-/

namespace Voronoi.Threes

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
open ShortPairs Needle

theorem reduce (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels)
    (p : Rising.Units P c ε η J 1)
    (a : 0 < A) (k : 1 ≤ K) (l : 1 ≤ n) (b : Guard.Bound (χ:=χ) (Last n K c J A) (Tier.Rate .height 2)) :
    Guard.Bound (χ:=χ) Needle.Three (Tier.Rate .height 2) := by
  obtain ⟨B,u,z,w⟩ := Ratios.framed pv pz p.toSetup
  obtain ⟨f,s,h⟩ := large pv pz a (filter l k b)
  exact ⟨_,(Tier.Rate.const 2).mul (((Tier.Rate.const B).mul s).add z),w (f:=f) Three.stable h⟩

end
end Voronoi.Threes
