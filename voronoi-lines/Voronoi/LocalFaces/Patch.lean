import Voronoi.LocalFaces.Direction

/-!
# Using an earlier observation as the base of every secant
-/

namespace Voronoi.LocalFaces

open Finset Exponent Exponent.Nearest Departure Arena Timeline
open scoped Classical
noncomputable section

variable {f : Frame R3} {α β : ℝ} {X Y N T P Q : R3}
variable {ι : Type} {E V : Finset ι} {u v : ι → Site R3} {A B : ι}
variable {n m k : ℕ} {Y₀ : Fin n → ι → R3} {d : Fin n → ι → ℝ}
variable {i j : Fin n} {t : Fin m ↪o Fin n}

def point (Y₀ : Fin n → ι → R3) (i j : Fin n) (A : ι) :=
  Frame.direction (Y₀ j A - Y₀ i A)

theorem turn (p : Vane.Panel E f u v Y₀ d) (y : i < j) (h : A ∈ E) :
    ‖point Y₀ i j A‖ = 1 ∧
      3/4 ≤ inner ℝ (point Y₀ i j A) (Vane.turn f (Vane.face f (Y₀ j A))).T := by
  let g := Vane.turn f (Vane.face f (Y₀ j A))
  have a : g.N = f.N := Vane.turn_N ..
  have r := (p.tilt j A h A h).1
  have b : Framed f (d j A) (u A) :=
    ⟨r.1,by linarith only [r.2,abs_nonneg (inner ℝ (u A).u f.N)]⟩
  have w : ‖Y₀ j A-g.N‖ = d j A := by rw [a,p.dist _ _ h]
  have x := Vane.step (Vane.framed b (Vane.face f (Y₀ j A))) (p.orth j A h)
    w le_rfl (p.unit j A h) (p.small j A h) (Vane.forward ..)
  have z : 10*‖Y₀ i A-g.N‖ ≤ d j A := by
    rw [a,p.dist _ _ h]
    apply le_trans _ (p.gap y _ h _ h)
    exact mul_le_mul_of_nonneg_right (by linarith only [Vane.large]) (p.pos _ _ h).le
  have q := direction (p.pos _ _ h) w z (by linarith only [(abs_le.mp x).1])
  exact ⟨Frame.dir_unit q.1,q.2⟩

end
end Voronoi.LocalFaces
