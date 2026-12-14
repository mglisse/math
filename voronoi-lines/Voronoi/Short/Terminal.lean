import Voronoi.Short.Parts
import Voronoi.Log.ChartRule
import Voronoi.Log.VerticalBand
import Voronoi.Exponent.TallDecomposition

/-!
# The one-chart and terminal diameter estimates
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

open Log

open Local

theorem one_chart (big : 1 ≤ K) : Voronoi.Short.Feasible 0 (fun _ => OneChart K) := by
  obtain ⟨_,cuts⟩ := RealAlgebra.Context.annular 0
  obtain ⟨n,l,κ,g⟩ := Chart.chart_rule cuts Frame.euclidean big
  let Single (S : Sample R3) := ∀ i ∈ S.M, ∀ j ∈ S.M, j = i
  have simple : Voronoi.Short.Feasible 0 (fun _ => Single) := Voronoi.Short.Feasible.single fun _ _ t => t
  refine simple.spatial (g 0).pos n (Slow.const l) ?_
  rintro q S ⟨s,B,h⟩
  refine ⟨S.Y s,?_,?_⟩
  · intro i hi A
    refine (g q).apply (s:=s) (B:=B) (h i hi).query A ?_
    intro x y f k
    obtain ⟨j,hj,d⟩ := f.2 k
    rw [dist_eq_norm] at d
    have p := Sample.hit hj
    exact ⟨j,p,h _ p.mem,d⟩
  · intro i hi
    apply represents
    intro j hj a ha
    obtain ⟨ja,je⟩ := mem_fiber.mp hj
    obtain ⟨aa,ae⟩ := mem_fiber.mp ha
    apply S.center_inj aa ja
    have eq := congrArg s.physical (ae.trans je.symm)
    simpa only [Sample.Y,s.physical_chart] using eq

theorem bounded_terminal (big : 1 ≤ C) : Voronoi.Short.Feasible 0 (fun _ => BoundedBand C) := by
  refine (one_chart (show 1 ≤ 405+2*C by linarith only [big])).normalize ?_
  rintro _ S ⟨a,D,p,w⟩
  refine S.represents_inUnits 0 p (LargeDiameter.standard Frame.euclidean big ⟨a.1.scaled p,?_⟩
    (fun _ hi => normal_band p (w _ hi)))
  intro i hi
  rw [Sample.scaled_r,Sample.scaled_d,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (a.2 _ hi) p.le

theorem tall_heights (big : 1 ≤ K) : Voronoi.Short.Feasible 0 (fun _ => Tall.AllHeights K) := by
  obtain ⟨_,_,cuts⟩ := RealAlgebra.Context.high 0
  obtain ⟨B,n,l,g⟩ := Vertical.stages Frame.euclidean cuts K
  have terminal : Voronoi.Short.Feasible 0 (fun _ => Tall.Terminal K) := by
    refine (one_chart (show 1 ≤ 4*(4*K^2) by nlinarith only [big])).normalize ?_
    rintro _ S ⟨N,b,H,p,w⟩
    exact b.chart p w
  refine terminal.bands B n (Slow.const l) ?_
  rintro q S ⟨N,d⟩
  refine ⟨S.Z N,fun _ hi => d.pos hi,?_,fun _ h band => represents ⟨N,d.sub h,band⟩⟩
  intro A
  exact g d A q

theorem diameter_stage (big : 201 ≤ C) (ht : 8*C ≤ H) :
    Voronoi.Short.Feasible 0 (fun _ => DiameterBand C H) := by
  refine (tall_heights (K:=2*C) (by linarith only [big])).normalize ?_
  exact fun _ _ s => Tall.normalize big ht s

end
end Voronoi.Short
