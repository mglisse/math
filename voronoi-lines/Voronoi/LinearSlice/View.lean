import Voronoi.LinearSlice.Order
import Voronoi.Reach.Main
import Voronoi.Log.Checkpoints
import Voronoi.Exponent.SingleTests

/-!
# Coordinates in a physical horizontal plane
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Set Reach
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}

/-- Height in direction U. The first horizontal coordinate is
chosen after fixing the finite list of heights. -/
structure View where
  U : R3
  W : R3
  D : R3
  inj : ∀ ⦃P Q : R3⦄, inner ℝ P U = inner ℝ Q U →
    inner ℝ P W = inner ℝ Q W → inner ℝ P D = inner ℝ Q D → P = Q

namespace View

variable (f : View)

def Z (P : R3) := inner ℝ P f.U
def xy (P : R3) : ℂ := ⟨inner ℝ P f.W,inner ℝ P f.D⟩
def loc (M : Site R3) (z : ℝ) := f.xy (place M f.U z)
def up (M : Site R3) := inner ℝ M.u f.U ≠ 0

def dx (M : Site R3) (P : R3) := (f.xy P).re - (f.loc M (f.Z P)).re
def dy (M : Site R3) (P : R3) := (f.xy P).im - (f.loc M (f.Z P)).im

theorem continuous_z : Continuous f.Z := by unfold Z; fun_prop

theorem continuous_xy : Continuous f.xy :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun P : R3 => (inner ℝ P f.W,inner ℝ P f.D)) by fun_prop)

theorem at_foot (p : f.up M) (X : R3) :
    f.xy (M.foot X) = f.loc M (f.Z (M.foot X)) := by
  rw [loc,Z,Site.foot,own p]

theorem clear (p : f.up M) (X : R3) : f.dx M (M.foot X) = 0 := by
  rw [dx,f.at_foot p,sub_self]

theorem same {P Q : R3} (z : f.Z P = f.Z Q) (e : f.xy P = f.xy Q) : P = Q :=
  f.inj z (congrArg Complex.re e) (congrArg Complex.im e)

theorem basis (g : Frame R3) (nz : inner ℝ g.e W ≠ 0)
    (a : inner ℝ P g.N = inner ℝ Q g.N)
    (b : inner ℝ P W = inner ℝ Q W)
    (d : inner ℝ P g.T = inner ℝ Q g.T) : P = Q := by
  have eq : inner ℝ P g.e = inner ℝ Q g.e := by
    conv_lhs at b => rw [g.split P]
    conv_rhs at b => rw [g.split Q]
    simp only [inner_add_left,real_inner_smul_left,a,d,add_right_inj] at b
    exact mul_right_cancel₀ nz b
  conv_lhs => rw [g.split P]
  conv_rhs => rw [g.split Q]
  rw [a,d,eq]

theorem separated [Fintype α] (unit : ‖U‖ = 1) (H : Fin b → ℝ)
    (apart : ∀ t i j, i ≠ j → place (A i) U (H t) ≠ place (A j) U (H t)) :
    ∃ f : View, f.U = U ∧ ∀ t, Function.Injective (fun i => (f.loc (A i) (H t)).re) := by
  obtain ⟨g,rfl⟩ := Frame.euclidean.vertical unit
  let P (t : Fin b) i := place (A i) g.N (H t)
  obtain ⟨W,a,c⟩ := Log.Wall.separate Frame.euclidean Finset.univ P
    apart {g.e} (by
      intro x m
      rw [Finset.mem_singleton.mp m]
      exact norm_ne_zero_iff.mp (g.norme.trans_ne one_ne_zero))
  refine ⟨⟨g.N,W,g.T,fun _ _ => basis g (a g.e (Finset.mem_singleton_self _))⟩,rfl,?_⟩
  intro t i j e
  exact by_contra fun n => c (Finset.mem_univ _) (Finset.mem_univ _) n t e

theorem choose [Fintype α] (sk : Skew A) (unit : ‖U‖ = 1) (H : Fin b → ℝ) :
    ∃ f : View, f.U = U ∧ ∀ t, Function.Injective (fun i => (f.loc (A i) (H t)).re) :=
  separated unit H (fun _ _ _ n => sk.disjoint _ _ n _ _)

end View

end
end Voronoi.LinearSlice
