import Voronoi.MotionBound.Profile

/-!
# The new motion bound for both conventions on ties
-/

namespace Voronoi.MotionBound

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {d n m k n₀ m₀ h J b : ℕ} {f g : ℕ → ℕ} {χ : Option ℕ}

open Exposure.Flow.Single
open MovingPairs (Options)

theorem motion (χ : Option ℕ) : ∃ V : ℕ → Short.Motion χ, Profile V := by
  cases χ with
  | some d => exact exposed d
  | none =>
    obtain ⟨V,h⟩ := exposed 0
    exact ⟨fun i => Current.ordinary (V i),h.need,h.price⟩

theorem estimate (χ : Option ℕ) :
    ∃ V : ℕ → Short.Motion χ, ∃ C : ℕ, ∀ h,
      (V h).need ≤ (logStar h+2)^C ∧ ∀ b, (V h).price b h ≤ 2^((logStar h+2)^C) := by
  obtain ⟨V,p⟩ := motion χ
  obtain ⟨C,c⟩ := MovingPairs.together p.need (p.price (fun h => (V h).need))
  exact ⟨fun h => Current.initial (V h),C,fun h => ⟨(c h).1,fun _ => (c h).2⟩⟩

theorem weaker {V : ℕ → Short.Motion χ} (h : Profile V) : Current.Profile .height V :=
  ⟨h.need,fun b => (h.price b).lift (by decide)⟩

end
end Voronoi.MotionBound
