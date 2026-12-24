import Voronoi.Short.Parts
import Voronoi.Short.Geometry

/-!
# The one-chart and terminal diameter estimates
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {χ : Option ℕ} [Geometry χ]
variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

open Log

open Local

theorem one_chart (big : 1 ≤ K) (U₀ : (ℕ → ℕ) → Prop := Slow) [Costs U₀] :
    Voronoi.Short.Feasible (χ:=χ) 0 (fun _ => OneChart K) U₀ := by
  obtain ⟨n,l,κ,g⟩ := Geometry.chart (χ:=χ) big
  let Single (S : Sample R3 χ) := ∀ i ∈ S.M, ∀ j ∈ S.M, S.X j = S.X i
  have simple : Voronoi.Short.Feasible (χ:=χ) 0 (fun _ => Single) U₀ := Voronoi.Short.Feasible.one_center fun _ _ t => t
  refine simple.spatial (g 0).pos n (Costs.constant (B:=U₀) l) ?_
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
    obtain ⟨_,je⟩ := mem_fiber.mp hj
    obtain ⟨_,ae⟩ := mem_fiber.mp ha
    have eq := congrArg s.physical (ae.trans je.symm)
    simpa only [Sample.Y,s.physical_chart] using eq

theorem bounded_terminal (big : 1 ≤ C) (U₀ : (ℕ → ℕ) → Prop := Slow) [Costs U₀] :
    Voronoi.Short.Feasible (χ:=χ) 0 (fun _ => BoundedBand C) U₀ := by
  refine (one_chart (show 1 ≤ 405+2*C by linarith only [big]) U₀).normalize ?_
  rintro _ S ⟨a,D,p,w⟩
  refine S.represents_inUnits 0 p (LargeDiameter.standard Frame.euclidean big ⟨a.1.scaled p,?_⟩
    (fun _ hi => normal_band p (w _ hi)))
  intro i hi
  rw [Sample.scaled_r,Sample.scaled_d,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (a.2 _ hi) p.le

theorem tall_heights (big : 1 ≤ K) (U₀ : (ℕ → ℕ) → Prop := Slow) [Costs U₀] :
    Voronoi.Short.Feasible (χ:=χ) 0 (fun _ => Tall.AllHeights K) U₀ := by
  obtain ⟨B,n,l,g⟩ := Geometry.tall (χ:=χ) K
  have terminal : Voronoi.Short.Feasible (χ:=χ) 0 (fun _ => Tall.Terminal K) U₀ := by
    refine (one_chart (show 1 ≤ 4*(4*K^2) by nlinarith only [big]) U₀).normalize ?_
    rintro _ S ⟨N,b,H,p,w⟩
    exact b.chart p w
  refine terminal.bands B n (Costs.constant (B:=U₀) l) ?_
  rintro q S ⟨N,d⟩
  refine ⟨S.Z N,fun _ hi => d.pos hi,?_,fun _ h band => represents ⟨N,d.sub h,band⟩⟩
  intro A
  exact g d A q

theorem diameter_stage (big : 201 ≤ C) (ht : 8*C ≤ H) :
    Voronoi.Short.Feasible (χ:=χ) 0 (fun _ => DiameterBand C H) := by
  refine (tall_heights (K:=2*C) (by linarith only [big])).normalize ?_
  exact fun _ _ s => Tall.normalize big ht s

end
end Voronoi.Short
