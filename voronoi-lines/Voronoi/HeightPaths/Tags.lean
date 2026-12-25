import Voronoi.HeightPaths.Parameters

/-!
# Finitely many codes for rising paths inside a window
-/

namespace Voronoi.HeightPaths

open Finset Exponent Exponent.Mixed CenterSlice Log
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}
variable {n m q b₀ d : ℕ} {S : Set E}

open Set RealAlgebra RealAlgebra.Context

namespace Params

theorem bound (n : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ a : Params n, ∃ tag : R3 → Fin m, ∀ x y, a.holds x →
      tag x = tag y → a.rise x ≤ a.rise y → Climb {z | a.holds z} a.rise x y := by
  let V := ((ℝ × ℝ) × ℝ) × ℝ
  let F (z : V) := Context.point z.1.1.2 z.1.2 z.2
  let d (z : V) := z.1.1.1
  let P (a : Params n) (z : V) := a.holds (F z) ∧ a.rise (F z) = d z
  have p : (line (Params n)).next.next.next.formula P :=
    test_formula (line (Params n)).last_space (scalar_line _).lift.lift.lift
  obtain ⟨m,pos,k⟩ := (Rising.first (Params n)).next.next.next.bound p
  refine ⟨m,pos,?_⟩
  intro a
  let c (x : R3) : V := (((a.rise x,inner ℝ x Frame.euclidean.N),inner ℝ x Frame.euclidean.T),
    inner ℝ x Frame.euclidean.e)
  have eq (x) : F (c x) = x := (Frame.euclidean.split x).symm
  have cont : Continuous F := by unfold F Context.point; fun_prop
  obtain ⟨t,h⟩ := k a
  refine ⟨t ∘ c,?_⟩
  intro x y g e le
  have base : P a (c x) := by unfold P; rw [eq]; exact ⟨g,rfl⟩
  have curve : Climb {z | P a z} d (c x) (c y) := h _ _ base e le
  have res : Climb {z | a.holds z} a.rise (F (c x)) (F (c y)) :=
    curve.map cont.continuousOn (fun _ m => m.1) (fun _ m => m.2)
  rwa [eq,eq] at res

end Params

end
end Voronoi.HeightPaths
