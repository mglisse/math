import Voronoi.Log.Trees
import Voronoi.Log.Sweep
import Voronoi.Log.Angular
import Voronoi.Exponent.AngularDecomposition

/-!
# Costs shared by all uses of moving feet and angle growth
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Nearest Budget Rate

variable {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D j l : ℕ}

/-- Choose the geometric constants once. The graph parameter q
can then be freely chosen in all subsequent applications. -/
noncomputable def motion (q : ℕ) : LiftedSlice.MovingTest R3 q :=
  Sweep.test Frame.euclidean (Classical.choose_spec Gate.codes) q

theorem motion_cost (b : ℕ) : Poly ((motion 0).price b) :=
  Sweep.poly _ _

theorem angle_test : Nonempty (Angle.Family R3) := by
  obtain ⟨d⟩ := RealAlgebra.Context.angular 0
  exact Angle.test Frame.euclidean d

theorem flag_cost (P : Angle.Family R3) (n m : ℕ) :
    Poly (Flags.price (motion 0) n m P.l) :=
  ((Poly.const (m^n)).mul (motion_cost n)).add (Poly.const (n*P.l))

theorem small_cost (P : Angle.Family R3) (n : ℕ) :
    Poly (NearFoot.Cheap.budget (P.atQ 0) (motion 0) n) :=
  (Poly.const (2^n)).mul ((Poly.const P.l).add (motion_cost _))

end Voronoi.Log
