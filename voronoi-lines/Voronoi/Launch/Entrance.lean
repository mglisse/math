import Voronoi.Launch.Ramp
import Voronoi.Gate.Start

/-!
# The common budget for the preliminary spatial reductions
-/

namespace Voronoi.Launch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ∀ h, Climb.Setup p (V h)}

theorem entrance (p : Plot.Parameters χ) (F : ℕ) (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 p.angles.labels) :
    Needle.Uniform (Gate.Entrance p F) (Tier.Rate .height 2) := by
  obtain ⟨g,b,y⟩ :=
    ((((launch p F pv pz).and (Routes.wide p F pz)).and
    ((Routes.sliding p pv pz).and (Routes.gained p pz))).and
    (Span.prices (μ:=.height) (χ:=χ) |>.and (Needle.Uniform.fixed (Tier.Rate .height 2) (F+1))))
  refine ⟨g,b,?_⟩
  intro h n a
  obtain ⟨⟨⟨c,l⟩,d,e⟩,x,v⟩ := y _ _ a
  exact ⟨c,l,d,e,x,by omega,by omega⟩

end
end Voronoi.Launch
