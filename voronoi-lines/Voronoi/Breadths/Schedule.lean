import Voronoi.Turning.All
import Voronoi.Breadth.Count

/-!
# Counting one schedule of ordered radius bands
-/

namespace Voronoi.Breadths

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Ribbon
variable {D : ℕ}

theorem schedule (s : Rate μ 1 x) (t : Rate μ 2 f) :
    Guard.Bound (χ:=χ) (fun S => Schedule S (x (levels S.n)) (f (levels S.n))) (Rate μ 2) := by
  obtain ⟨l,h,v⟩ := Turning.compose χ s t
  refine ⟨l,h,?_⟩
  rintro S ⟨c,b,t⟩
  obtain ⟨p,rfl⟩ := Ribbon.plan b
  exact v p t

end
end Voronoi.Breadths
