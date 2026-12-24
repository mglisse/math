import Voronoi.Envelope.Ends

/-!
# Bilinear parametrizations and one polynomial inequality per competitor
-/

namespace Voronoi.Envelope

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {α : Type} {S : Finset α} {a b c k x : α}
variable {d e t u v w z l h : ℝ} {M T : Finset ℝ} {m n p q r s : ℕ}

structure Sheet where
  o : R3
  axis : R3
  dir : R3
  bend : R3

def Sheet.velocity (C : Sheet) (t : ℝ) := C.dir + t • C.bend

def Sheet.point (C : Sheet) (t z : ℝ) :=
  C.o + t • C.axis + z • C.velocity t

theorem Sheet.cont (C : Sheet) : Continuous (fun p : ℝ × ℝ => C.point p.1 p.2) := by
  unfold point velocity
  fun_prop

theorem Sheet.offset (C : Sheet) (t z w : ℝ) :
    C.point t w = C.point t z + (w-z) • C.velocity t := by
  unfold point
  rw [sub_smul]
  abel

structure Obstacle where
  sheet : Sheet
  base : Site R3
  other : Site R3

def Obstacle.test (P : Obstacle) (t z : ℝ) :=
  P.other.score (P.sheet.point t z) - P.base.score (P.sheet.point t z)

def Obstacle.endAt (P : Obstacle) (d t z : ℝ) := EndAt (P.test t) d z

def Obstacle.ok (P Q : Obstacle) (d t : ℝ) := Accepts (P.test t) (Q.test t) d

open RealAlgebra RealAlgebra.Context

variable {A R W : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → ℝ}

theorem point_poly (j : A → Sheet) (x : D.scalar X) (y : D.scalar Y) :
    D.vector (fun a w => (j a).point (X a w) (Y a w)) :=
  ((D.vector_const (fun a => (j a).o)).add
    ((D.vector_const (fun a => (j a).axis)).smul x)).add
    (((D.vector_const (fun a => (j a).dir)).add
       ((D.vector_const (fun a => (j a).bend)).smul x)).smul y)

theorem test_poly (j : A → Obstacle) (x : D.scalar X) (y : D.scalar Y) :
    D.scalar (fun a w => (j a).test (X a w) (Y a w)) :=
  let v := point_poly (fun a => (j a).sheet) x y
  (v.score (fun a => (j a).other)).sub (v.score (fun a => (j a).base))

theorem end_formula (j : A → Obstacle) (d : A → ℝ) (x : D.scalar X) (y : D.scalar Y) :
    D.formula (fun a w => (j a).endAt (d a) (X a w) (Y a w)) := by
  unfold Obstacle.endAt EndAt
  have v := test_poly j x.lift D.last
  refine (test_poly j x y).zero.and
    (((D.fixed (fun a => d a = 0)).imp (formula.forall_real v.zero)).and
      (formula.forall_real ?_))
  have s := D.next.scalar_const d
  exact (v.le (D.next.scalar_real 0)).imp ((s.mul D.last).le (s.mul y.lift))

end
end Voronoi.Envelope
