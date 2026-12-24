import Voronoi.Threes.Basic
import Voronoi.Needle.Reduce

/-!
# Discarding triples of large relative diameter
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

theorem large (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels)
    (h : 0 < A) (v : Guard.Bound (χ:=χ) (Base c J A) (Tier.Rate .height 2)) :
    Guard.Bound (χ:=χ) (Flight.Framed Three c J) (Tier.Rate .height 2) := by
  apply cut (Breadths.count pv pz (by positivity : 0 < 1/A)) v
  rintro S ⟨d,a,t,U,g,b⟩
  refine ⟨fun i => A*a i ≤ 1,?_,fun I j l =>
    ⟨fun _ m => d _ (j m),a,t,U,g.sub j,⟨b.unit,fun _ m => b.near _ (j m)⟩,l⟩⟩
  intro I j l i m
  have y : 1/A ≤ a i := (div_le_iff₀' h).mpr (le_of_not_ge (l i m))
  obtain ⟨x,q,z,r,f⟩ := (g.band _ (j m)).1
  rw [one_mul] at f
  exact ⟨x,q,z,r,(mul_le_mul_of_nonneg_right y (S.positive_d _ (j m)).le).trans f⟩

end
end Voronoi.Threes
