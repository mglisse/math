import Explicit.Variables

/-!
# Four exact expansions and error estimates
-/

noncomputable section
namespace FreeLines.Explicit.Box

variable (b : Box)

def quadratic (x : ℝ) (z : Chart) := b.s^2 * b.v z^2 * x^2

def axisError (x : ℝ) (z : Chart) :=
  b.s*x*b.M*z.2.1 + b.quadratic x z + b.remainder 1 x 0 0 z

def nearError (x P : ℝ) (z : Chart) :=
  b.s*x*(-(b.M*z.2.1) + 4*b.v z*(b.t z - P)) + b.quadratic x z +
    b.remainder (-1) x (P^2+1) P z

def pairError (x y : ℝ) (z : Chart) :=
  (2*b.s^2*b.u z*b.w z+b.s*(x+y)*(b.v z^2+b.s^2*b.w z^2))*b.M⁻¹

def nearAverage (x r : ℝ) (z : Chart) :=
  (b.nearError r b.p z + b.axisError x z)/2

def Y (z : Chart) := b.s^2*b.u z + b.s*b.w z
def Z (z : Chart) := b.s*b.t z + b.E z

def farError (z : Chart) :=
  b.Y z^2 + 2*b.E z*(b.s*b.t z) + (b.s*b.t z)^2 +
    (b.s^2*b.v z*b.Y z - b.s^3*b.w z*b.Z z)^2 - (b.s^3*b.w z)^2 - (b.s^2*b.v z)^2

theorem axis_expansion (x : ℝ) (z : Chart) :
    axial x b.s (b.center z) = z.1 + b.axisError x z := by
  have eq : axial x b.s (b.center z) =
      2 * b.U x 0 z + (b.T x 0 z)^2 + b.remainder 1 x 0 0 z := by
    simp [axial, center, closeTerm, remainder, U, T]
  rw [eq]
  unfold axisError quadratic U T u w
  ring

theorem near_expansion (r P : ℝ) (z : Chart) :
    leftTerm r P b.s (b.center z) =
      2*((b.t z-P)^2-1) - z.1 + b.nearError r P z := by
  have eq : leftTerm r P b.s (b.center z) =
      2*(-1)*b.U r (P^2+1) z + (b.T r P z)^2 + b.remainder (-1) r (P^2+1) P z := by
    simp only [leftTerm, center, closeTerm, remainder, U, T, add_assoc]
  rw [eq]
  unfold nearError quadratic U T u w
  ring

theorem pair_expansion (x y : ℝ) (z : Chart) :
    difference x y b.s (b.center z) / b.M = z.2.1 + b.pairError x y z := by
  unfold difference center pairError w
  simp only
  field_simp [b.Mpos.ne']
  ring

theorem far_expansion (z : Chart) :
    farTerm b.q b.s (b.center z) = b.E z ^ 2 - 1 + b.farError z := by
  unfold farTerm center
  simp only
  rw [show b.s*b.t z + b.v z - b.q = b.Z z by unfold Z v; ring]
  unfold test farError Y Z
  ring

theorem capQuadratic {x : ℝ} (hx : |x| ≤ b.M) :
    Cap b.M 0 (4/10000) (b.quadratic x) :=
  ((b.capS.sq.mul b.capV.sq).mul (Cap.unit b.one hx).sq).weaken (by norm_num) (by norm_num)

theorem capAxisError {x : ℝ} (hx : |x| ≤ b.M) :
    Cap b.M 0 (194/10000) (b.axisError x) := by
  have a := ((b.capS.mul (Cap.unit b.one hx)).mul b.capM).mul (Cap.coord₂ b.one)
  exact ((a.add (b.capQuadratic hx)).add (b.capAxisRest hx)).weaken (by norm_num) (by norm_num)

theorem capNearError {r : ℝ} (hr : |r| ≤ b.M) :
    Cap b.M 0 (1794/10000) (b.nearError r b.p) := by
  have d : Cap b.M 0 2 (fun z => b.t z - b.p) := by
    simp only [t, add_sub_cancel_left]
    exact b.capC
  have a := (b.capM.mul (Cap.coord₂ b.one)).neg.add ((b.cap4.mul b.capV).mul d)
  have f := (b.capS.mul (Cap.unit b.one hr)).mul a
  exact ((f.add (b.capQuadratic hr)).add (b.capNearRest hr b.near)).weaken
    (by norm_num) (by norm_num)

theorem near_bound {x r : ℝ} (hx : |x| ≤ b.M) (hr : |r| ≤ b.M) :
    Bound (1/10) (b.nearAverage x r) :=
  ((b.capNearError hr).add (b.capAxisError hx)).half.zero.mono (by norm_num)

theorem axis_bound {x : ℝ} (hx : |x| ≤ b.M) : Bound (1/10) (b.axisError x) :=
  (b.capAxisError hx).zero.mono (by norm_num)

theorem pair_bound {x y : ℝ} (hx : |x| ≤ b.M) (hy : |y| ≤ b.M) :
    Bound (1/10) (b.pairError x y) := by
  have a : Cap b.M 1 (30/10000) (fun z => 2*b.s^2*b.u z*b.w z) :=
    (((b.cap2.mul b.capS.sq).mul b.capU).mul b.capW).weaken (by norm_num) (by norm_num)
  have d : Cap b.M 2 (25/10000) (fun z => b.s^2*b.w z^2) :=
    (b.capS.sq.mul b.capW.sq).weaken (by norm_num) (by norm_num)
  have w := (b.capS.mul ((Cap.unit b.one hx).add (Cap.unit b.one hy))).mul (b.capV.sq.add d)
  exact ((a.add w).mul b.capI).zero.mono (by norm_num)

theorem capY : Cap b.M 0 (6/100) b.Y := by
  have u : Cap b.M 0 (3/10000) (fun z => b.s^2*b.u z) :=
    (b.capS.sq.mul b.capU).weaken (by norm_num) (by norm_num)
  exact (u.add (b.capS.mul b.capW)).weaken le_rfl (by norm_num)

theorem capST : Cap b.M 0 (2/100) (fun z => b.s*b.t z) :=
  (b.capS.mul b.capT).weaken (by norm_num) (by norm_num)

theorem capSlope₁ : Cap b.M 0 (5/1000000) (fun z => b.s^3*b.w z) := by
  simp only [pow_succ b.s 2]
  exact ((b.capS.sq.mul b.capS).mul b.capW).weaken (by norm_num) (by norm_num)

theorem capSlope₂ : Cap b.M 0 (2/10000) (fun z => b.s^2*b.v z) :=
  (b.capS.sq.mul b.capV).weaken (by norm_num) (by norm_num)

theorem far_bound : Bound (1/10) b.farError := by
  have z : Cap b.M 0 3 b.Z := (b.capST.add b.capE).weaken le_rfl (by norm_num)
  have q := (b.capSlope₂.mul b.capY).sub (b.capSlope₁.mul z)
  have a := (b.capY.sq.add ((b.cap2.mul b.capE).mul b.capST)).add b.capST.sq
  exact (((a.add q.sq).sub b.capSlope₁.sq).sub b.capSlope₂.sq).zero.mono (by norm_num)

end FreeLines.Explicit.Box
