import Voronoi.Departure.Origin

/-!
# Reading a direction comparison for the alternating edges test
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j h l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

namespace Book.Valid

theorem cap_limit : accuracy ≤ 1000*tolerance := by
  unfold accuracy
  linarith only [tuned.pos]

theorem view_before (g : B.Valid) (O : R3) (mi : i ∈ B.V) (mj : j ∈ B.V)
    (diff : B.route.label i ≠ B.route.label j) (ord : B.order u i ≤ B.order u j) :
    Before B.f (B.shifted O i) (B.shifted O j) (4*B.lo u) B.η (1000*tolerance) := by
  have sm := g.sample u
  have l := mul_le_mul cap_limit sm.1 (g.spans.pos u).le (by linarith only [tuned.pos])
  refine ⟨g.cap mj,g.cap mi,(g.tilt _ mj).trans l,(g.tilt _ mi).trans l,?_⟩
  intro stable
  have w : Angular.Window tol (4*B.lo u) 0 :=
    ⟨by norm_num [tol],by norm_num [tol],g.time sm,g.end_time sm,
      by rw [abs_zero]; exact mul_nonneg (by norm_num [tol]) (g.time sm).le⟩
  have ne := Angular.distinct (g.near mj sm) (g.near mi sm) w stable (g.dir mj mi diff.symm)
  rw [← view_eq] at ne
  exact lt_of_le_of_ne (by rw [view_sub]; exact sub_nonneg.mpr ord) ne.symm

end Book.Valid

end
end Voronoi.Departure
