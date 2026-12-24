import Voronoi.Current.Motion
import Voronoi.Interleave.Exact

/-!
# Moving pairs for either convention on ties
-/

namespace Voronoi.Current

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {d n m k h J b : ℕ} {f g x : ℕ → ℕ} {χ : Option ℕ}

def ordinary (V : Short.Motion (some 0)) : Short.Motion none where
  need := V.need
  price := V.price
  slow := V.slow
  cover := by
    intro q S F b L R
    exact fun a p c l m => V.cover q (S:=ContactOrder.recorded S) (F:=F) a p c l
      (fun _ _ g => Interleave.expose_moves (m g))

theorem motion_for (μ : Basis) (χ : Option ℕ) : ∃ V : ℕ → Short.Motion χ, Profile μ V := by
  cases χ with
  | some d => exact exposed μ d
  | none =>
    obtain ⟨V,h⟩ := exposed μ 0
    exact ⟨fun i => ordinary (V i),h.need,h.price⟩

theorem motion (χ : Option ℕ) : ∃ V : ℕ → Short.Motion χ, Regular V :=
  motion_for .exponential χ

end
end Voronoi.Current
