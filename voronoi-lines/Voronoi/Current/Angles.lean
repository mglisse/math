import Voronoi.Current.Exact
import Voronoi.Interleave.Uniform

/-!
# A fixed price for angle tests
-/

namespace Voronoi.Current

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {d n m k h J b : ℕ} {f g x : ℕ → ℕ} {χ : Option ℕ}

open Exponent Exponent.Nearest

theorem angles (χ : Option ℕ) :
    ∃ Z : Short.Angles χ, ∃ l, Z.labels = fun _ => l := by
  cases χ with
  | some d => exact Exposure.constant_angles d
  | none =>
    obtain ⟨Z,l,f⟩ := Exposure.constant_angles 0
    let B : Log.Angle.Family R3 :=
      ⟨Z.δ,Z.pos,Z.small,Z.K,Z.large,Z.b,Z.l,Z.many,fun u S N p a c v w g =>
        (Z.cover u (ContactOrder.recorded S) N p a c v w g).mono (fun _ _ h => Interleave.expose_across h)⟩
    refine ⟨⟨B,fun _ => l,.const _,?_⟩,l,rfl⟩
    intro q S N p a c v w g
    have x := Z.bound q (ContactOrder.recorded S) N p a c v w g
    rw [f] at x
    exact x.mono (fun _ _ h => Interleave.expose_across h)


theorem angles_for (μ : Basis) (χ : Option ℕ) :
    ∃ Z : Short.Angles χ, Rate μ 0 Z.labels := by
  obtain ⟨Z,l,f⟩ := angles χ
  exact ⟨Z,by rw [f]; exact .const l⟩

theorem angles_cost (χ : Option ℕ) :
    ∃ Z : Short.Angles χ, Cost 0 Z.labels :=
  angles_for .exponential χ

end
end Voronoi.Current
