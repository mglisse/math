import Voronoi.Breadths.Rows

/-!
# When the width equals the diameter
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

theorem original (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (s : Rate μ 0 f)
    (t : Trial (χ:=χ) c ε η J n m f) :
    Guard.Bound (χ:=χ) (Original c ε η J n) (Rate μ 2) := by
  refine Guard.Bound.from_feasible (Trials.width (R3 × R3) pv (Span.diameter pv pz)
    (steps pv m) (price pv s) (20100/η) ?_)
  rintro q S ⟨w,tag,val,φ,p,g⟩
  suffices task : Tasks S φ w (fun S => OneBand S.M S.d) q (Breadth.steps (V (levels S.n)) m)
      (Breadth.price (V (levels S.n)) f) (20100/η) from
    ⟨φ,w,task.toGauge,task.local_test,task.terminal⟩
  apply p.tasks (V (levels S.n)) t q
  rintro F h ⟨d,l,b⟩
  refine ⟨d,l,?_⟩
  intro i m
  exact (g i (h m)).symm ▸ b i m

end
end Voronoi.Breadths
