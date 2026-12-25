import Voronoi.MotionBound.Universal

/-!
# The analytic estimate for the actual sample size
-/

namespace Voronoi.MotionBound

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {d n m k n₀ m₀ h J b : ℕ} {f g : ℕ → ℕ} {χ : Option ℕ}

open Exposure.Flow.Single
open MovingPairs (Options)

open Exposure.Flow (Active all_active)
open LinearSlice (finite_paths dense_axes)

theorem exposed (d : ℕ) : ∃ V : ℕ → Short.Motion (some d), Profile V := by
  obtain ⟨k,ax⟩ := dense_axes
  obtain ⟨n,p⟩ := finite_paths
  obtain ⟨m,c⟩ := Log.Gate.codes
  obtain ⟨n₀,m₀,_,s⟩ := PlaneCuts.uniform
  obtain ⟨W,_⟩ := Current.exposed .height d
  let V (h) := specialize (W 0) h (required n₀ d n m (Current.rounds h))
    (budget n₀ m₀ d n m k (Current.rounds h)) (by
      intro q S F b L R eq
      obtain ⟨g,u,v⟩ := ax (Active S) (all_active S)
      exact moving (J:=Current.rounds h) u v s p c (by rw [eq]; exact MonotoneSlice.tower_cap h))
  have a : Rate .height 0 (fun h => (V h).need) :=
    (count n₀ d n m).add (.const (W 0).need)
  refine ⟨fun h => Current.initial (V h),a,?_⟩
  intro b
  have t := total n₀ m₀ d n m k a
  change Rate .height 1 (fun h => if h = h then
    budget n₀ m₀ d n m k (Current.rounds h) (V h).need else
      (W 0).price (V h).need h)
  simpa only [if_true] using t

end
end Voronoi.MotionBound
