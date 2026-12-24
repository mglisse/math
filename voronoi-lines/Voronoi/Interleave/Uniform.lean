import Voronoi.Interleave.Exact
import Voronoi.Exposure.Angles

/-!
# Motion and constant angle prices for both kinds of sample
-/

namespace Voronoi.Interleave

open Finset Exponent Exponent.Nearest Exponent.Count Exponent.Nearest.Polar
open scoped Classical
noncomputable section

theorem expose_across {S : Sample R3} {b : ℕ} {a z : Fin b → ℝ} {x y : S.label}
    {N : R3} {δ : ℝ} (p : Across S N δ a z x y) : Across (ContactOrder.recorded S) N δ a z x y := by
  intro t
  obtain ⟨W,⟨⟨m,l,r,n⟩,h,b,c,v⟩,u⟩ := p t
  exact ⟨W,⟨⟨m,l,r,n⟩,h,b,c,v⟩,u⟩

theorem angles (χ : Option ℕ) :
    ∃ Z : Short.Angles χ, ∀ J, Agreement.Bound J Z.labels := by
  cases χ with
  | some d =>
    obtain ⟨Z,l,f⟩ := Exposure.constant_angles d
    exact ⟨Z,fun _ => by rw [f]; exact Agreement.Bound.const _⟩
  | none =>
    obtain ⟨Z,l,f⟩ := Exposure.constant_angles 0
    let B : Log.Angle.Family R3 :=
      ⟨Z.δ,Z.pos,Z.small,Z.K,Z.large,Z.b,Z.l,Z.many,fun u S N p a c v w g =>
        (Z.cover u (ContactOrder.recorded S) N p a c v w g).mono (fun _ _ h => expose_across h)⟩
    refine ⟨⟨B,fun _ => l,.const _,?_⟩,fun _ => Agreement.Bound.const l⟩
    intro q S N p a c v w g
    have x := Z.bound q (ContactOrder.recorded S) N p a c v w g
    rw [f] at x
    exact x.mono (fun _ _ h => expose_across h)

end
end Voronoi.Interleave
