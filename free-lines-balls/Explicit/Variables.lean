import Explicit.Contract

/-!
# Coordinates on the four sign boxes and the near-center error
-/

noncomputable section
namespace FreeLines.Explicit

/-- Two chosen centers, signs, and uniform size and scale assumptions. -/
structure Box where
  M : ℝ
  s : ℝ
  p : ℝ
  q : ℝ
  e : Bool
  f : Bool
  large : 4 ≤ M
  pos : 0 < s
  small : s ≤ 1 / (100*M^2)
  near : |p| ≤ M
  far : |q| ≤ M

namespace Box
variable (b : Box)

def C (z : Chart) := sign b.e + z.2.2.1
def E (z : Chart) := sign b.f + z.2.2.2
def t (z : Chart) := b.p + b.C z
def v (z : Chart) := b.q + b.E z
def u (z : Chart) := (z.1 - b.t z ^ 2)/2
def w (z : Chart) := b.M * z.2.1/2 - b.t z * b.v z
def center (z : Chart) : Chart := (b.u z, b.w z, b.t z, b.v z)

theorem one : 1 ≤ b.M := le_trans (by norm_num) b.large
theorem Mpos : 0 < b.M := lt_of_lt_of_le zero_lt_one b.one

theorem capS : Cap b.M (-2) (1/100) (fun _ => b.s) := by
  refine ⟨b.one, Bound.const ?_⟩
  rw [abs_of_pos b.pos, zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_div]
  exact b.small

theorem capM : Cap b.M 1 1 (fun _ => b.M) :=
  Cap.unit b.one (abs_of_pos b.Mpos).le

theorem capI : Cap b.M (-1) 1 (fun _ => b.M⁻¹) :=
  ⟨b.one,Bound.const (by rw [abs_of_pos (inv_pos.mpr b.Mpos), one_mul, zpow_neg, zpow_one])⟩

theorem cap1 : Cap b.M 0 1 (fun _ => 1) := Cap.num b.one (by norm_num)
theorem cap2 : Cap b.M 0 2 (fun _ => 2) := Cap.num b.one (by norm_num)
theorem cap4 : Cap b.M 0 4 (fun _ => 4) := Cap.num b.one (by norm_num)

theorem capC : Cap b.M 0 2 b.C := by
  have h := (Cap.num b.one (abs_sign b.e).le).add (Cap.coord₃ b.one)
  simpa only [one_add_one_eq_two] using h

theorem capE : Cap b.M 0 2 b.E := by
  have h := (Cap.num b.one (abs_sign b.f).le).add (Cap.coord₄ b.one)
  simpa only [one_add_one_eq_two] using h

theorem capT : Cap b.M 1 2 b.t := by
  have h : Cap b.M 1 1 b.C :=
    ⟨b.one, b.capC.zero.mono (by rw [one_mul,zpow_one]; linarith [b.large])⟩
  simpa only [one_add_one_eq_two] using (Cap.unit b.one b.near).add h

theorem capV : Cap b.M 1 2 b.v := by
  have h : Cap b.M 1 1 b.E :=
    ⟨b.one, b.capE.zero.mono (by rw [one_mul,zpow_one]; linarith [b.large])⟩
  simpa only [one_add_one_eq_two] using (Cap.unit b.one b.far).add h

theorem capU : Cap b.M 2 3 b.u := by
  have h : Cap b.M 2 1 (fun z => z.1) :=
    (Cap.coord₁ b.one).weaken (by norm_num) le_rfl
  exact (h.sub b.capT.sq).half.weaken (by norm_num) (by norm_num)

theorem capW : Cap b.M 2 5 b.w := by
  have h : Cap b.M 2 1 (fun z => b.M*z.2.1/2) :=
    (b.capM.mul (Cap.coord₂ b.one)).half.weaken (by norm_num) (by norm_num)
  exact (h.sub (b.capT.mul b.capV)).weaken le_rfl (by norm_num)

def U (x A : ℝ) (z : Chart) := b.u z + b.s*b.w z*x + A
def T (x P : ℝ) (z : Chart) := b.t z + b.s*b.v z*x - 2*P

/-- The part carrying the prefactor s² in the normalized near residual. -/
def remainder (d x A P : ℝ) (z : Chart) :=
  b.s^2 * (b.U x A z ^ 2 +
    (b.v z * (d+b.s^2*b.U x A z) - b.s^2*b.w z*b.T x P z)^2 -
    b.v z^2 - b.s^2*b.w z^2)

theorem capRemainder {d x A P : ℝ} (hd : |d| ≤ 1) (hx : |x| ≤ b.M)
    (hA : |A| ≤ 2*b.M^2) (hP : |P| ≤ b.M) :
    Cap b.M 0 (90/10000) (b.remainder d x A P) := by
  have a : Cap b.M 2 2 (fun _ => A) := ⟨b.one,Bound.const (by rwa [zpow_ofNat])⟩
  have X := Cap.unit b.one hx
  have swx : Cap b.M 2 1 (fun z => b.s*b.w z*x) :=
    ((b.capS.mul b.capW).mul X).weaken (by norm_num) (by norm_num)
  have cu : Cap b.M 2 6 (b.U x A) :=
    ((b.capU.add swx).add a).weaken le_rfl (by norm_num)
  have svx : Cap b.M 1 1 (fun z => b.s*b.v z*x) :=
    ((b.capS.mul b.capV).mul X).weaken (by norm_num) (by norm_num)
  have ct : Cap b.M 1 5 (b.T x P) :=
    ((b.capT.add svx).sub (b.cap2.mul (Cap.unit b.one hP))).weaken le_rfl (by norm_num)
  have cy : Cap b.M 0 2 (fun z => d + b.s^2*b.U x A z) :=
    (Cap.num b.one hd).add ((b.capS.sq.mul cu).weaken (d := 1) (by norm_num) (by norm_num))
      |>.weaken le_rfl (by norm_num)
  have cz : Cap b.M 1 1 (fun z => b.s^2*b.w z*b.T x P z) :=
    ((b.capS.sq.mul b.capW).mul ct).weaken (by norm_num) (by norm_num)
  have cross := (b.capV.mul cy).sub cz
  have hh : Cap b.M 4 25 (fun z =>
      (b.v z * (d+b.s^2*b.U x A z) - b.s^2*b.w z*b.T x P z)^2) :=
    cross.sq.weaken (by norm_num) (by norm_num)
  have vv : Cap b.M 4 4 (fun z => b.v z^2) := b.capV.sq.weaken (by norm_num) (by norm_num)
  have ww : Cap b.M 4 25 (fun z => b.s^2*b.w z^2) :=
    (b.capS.sq.mul b.capW.sq).weaken (by norm_num) (by norm_num)
  exact (b.capS.sq.mul (((cu.sq.add hh).sub vv).sub ww)).weaken (by norm_num) (by norm_num)

theorem capAxisRest {x : ℝ} (hx : |x| ≤ b.M) :
    Cap b.M 0 (90/10000) (b.remainder 1 x 0 0) :=
  b.capRemainder (by norm_num) hx (by rw [abs_zero]; positivity)
    (by rw [abs_zero]; exact b.Mpos.le)

theorem capNearRest {x P : ℝ} (hx : |x| ≤ b.M) (hP : |P| ≤ b.M) :
    Cap b.M 0 (90/10000) (b.remainder (-1) x (P^2+1) P) := by
  apply b.capRemainder (by norm_num) hx _ hP
  rw [abs_of_pos (by positivity : 0 < P^2 + 1)]
  have l := pow_le_pow_left₀ (abs_nonneg _) hP 2
  rw [sq_abs] at l
  nlinarith [b.large]

end Box
end FreeLines.Explicit
