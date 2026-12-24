import Voronoi.Interleave.Motion
import Voronoi.ContactOrder.Weak

/-!
# An exact sample is also a sample with no exceptional ties

This lets both versions of the geometry use one moving-pair theorem.
-/

namespace Voronoi.Interleave

open Finset Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical
noncomputable section

theorem expose_moves {S : Sample R3} {b : ℕ} {a z : Fin b → ℝ} {x y : S.label}
    (p : Moves S a z x y) : Moves (ContactOrder.recorded S) a z x y := by
  intro t
  obtain ⟨W,u,v⟩ := p t
  exact ⟨W,⟨u.mem,u.left,u.right,u.ne⟩,v⟩

theorem motion (χ : Option ℕ) (J : ℕ) :
    ∃ V : Short.Motion χ, ∀ b, Agreement.Bound J (V.price b) := by
  cases χ with
  | some d => exact Exposure.Flow.Iterated.motion d J
  | none =>
    obtain ⟨V,h⟩ := Exposure.Flow.Iterated.motion 0 J
    refine ⟨⟨V.need,V.price,V.slow,?_⟩,h⟩
    intro q S F b L R
    exact fun a p c l m => V.cover q (S:=ContactOrder.recorded S) (F:=F) a p c l (fun _ _ g => expose_moves (m g))

end
end Voronoi.Interleave
