import Voronoi.Breadths.Original

/-!
# When the width is larger than the diameter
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
open Breadth Bundle ContactOrder
open Ribbon (Edges Rows)
variable {ε τ : ℝ}

theorem enlarged (pv : Current.Profile μ V) (p : Setup c ε η J) (s : Rate μ 0 f)
    (t : Trial (χ:=χ) c ε η J n m f) :
    Guard.Bound (χ:=χ) (Enlarged c ε η J n) (Rate μ 2) := by
  obtain ⟨a,cut⟩ := boxes p t
  refine spatial (R3 × R3) pv (m:=a) (R:=20100/η)
    (u:=fun h => Breadth.price (V h) f) (steps pv m) (.const (m+1)) (price pv s) s.density.rise.rise ?_
  rintro S ⟨w,tag,val,φ,h⟩
  refine ⟨φ,w,h.tasks (V (levels S.n)) t _ (fun _ _ _ => trivial),?_⟩
  exact fun _ sub Z => cut _ _ _ _ _ Z (h.sub sub)

end
end Voronoi.Breadths
