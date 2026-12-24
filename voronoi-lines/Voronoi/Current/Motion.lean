import Voronoi.Current.Cost

/-!
# A moving-pair test chosen at the actual sample size
-/

namespace Voronoi.Current

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {d n m k h J b : ℕ} {f g x : ℕ → ℕ} {χ : Option ℕ}

open Exposure.Flow (Active all_active)
open Exposure.Flow.Iterated
open LinearSlice (finite_paths dense_axes)

theorem exposed (μ : Basis) (d : ℕ) :
    ∃ V : ℕ → Short.Motion (some d), Profile μ V := by
  obtain ⟨k,ax⟩ := dense_axes
  obtain ⟨n,p⟩ := finite_paths
  obtain ⟨m,c⟩ := Log.Gate.codes
  have t (J b) : Agreement.Bound (J+1) (budget (method μ) d n m k (J+2) b) :=
    (Agreement.Bound.const _).mul ((Agreement.Bound.const _).mul (bill_bound (method μ) d n m k (J+1)))
  let V (h : ℕ) : Short.Motion (some d) := {
    need := required (method μ) d n m (rounds h)
    price := budget (method μ) d n m k (rounds h)
    slow := fun b => (t (logStar h) b).slow
    cover := by
      intro q S F b L R
      obtain ⟨g,u,v⟩ := ax (Active S) (all_active S)
      exact moving (how:=method μ) (J:=rounds h) u v p c }
  exact ⟨_, regular (V:=V) (stages μ d n m) (total d n m k (stages μ d n m))⟩

end
end Voronoi.Current
