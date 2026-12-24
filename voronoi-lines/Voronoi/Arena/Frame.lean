import Voronoi.Arena.Open

/-!
# An affine order which respects strict comparisons of directions
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

open Filter
open scoped Topology
variable {γ : Type} [TopologicalSpace γ] {x : γ} {y : γ → R3} {b₀ : γ → Site R3}

structure Framed (f : Frame R3) (A : ℝ) (u : Site R3) : Prop where
  axis : ‖u.u-f.e‖ ≤ accuracy
  tilt : |inner ℝ u.u f.N| ≤ accuracy*A

structure Aligned (f : Frame R3) (A : ℝ) (u : Site R3) : Prop where
  axis : ‖u.u-f.e‖ ≤ 1000*tolerance
  tilt : |inner ℝ u.u f.N| ≤ tolerance*(4*A)

theorem Framed.nearby (a : Framed f A (b₀ x)) (h : Continuous b₀) (p : 0 < A) :
    ∀ᶠ u in 𝓝 x, Aligned f A (b₀ u) := by
  have v : ContinuousAt (fun t => ‖(b₀ t).u-f.e‖) x := by fun_prop
  have w : ContinuousAt (fun t => |inner ℝ (b₀ t).u f.N|) x := by fun_prop
  have t := a.axis
  have r := a.tilt
  unfold accuracy at t r
  have z : ‖(b₀ x).u-f.e‖ < 1000*tolerance := by linarith only [t,tuned.pos]
  have u : |inner ℝ (b₀ x).u f.N| < tolerance*(4*A) := by
    linarith only [r,mul_pos tuned.pos p]
  filter_upwards [v.eventually_lt_const z,w.eventually_lt_const u] with y e d
  exact ⟨e.le,d.le⟩

theorem Aligned.before (a : Aligned f (l p) u) (b : Aligned f (l p) v)
    (h : Axial.Windows patternFormat l z) (ne : u.u ≠ v.u)
    (x : Axial.view f (4*l p) u.u ≤ Axial.view f (4*l p) v.u) (O : R3) :
    Axial.Before f (u.inUnits O 1) (v.inUnits O 1) (4*l p)
      (1000*tolerance) (1000*tolerance) := by
  have pos : 0 < 4*l p := by linarith only [h.pos p]
  have t : Axial.Tilt f f (4*l p) tolerance :=
    ⟨pos,by linarith only [pos,h.size p],tuned.pos,tuned.tiny,
      by rw [sub_self,norm_zero]; linarith only [mul_pos tuned.pos pos],
      by rw [sub_self,norm_zero]; linarith only [tuned.pos]⟩
  exact t.before le_rfl b.axis a.axis b.tilt a.tilt (Ne.symm ne) x

end
end Voronoi.Arena
