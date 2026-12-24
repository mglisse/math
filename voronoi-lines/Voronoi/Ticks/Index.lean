import Voronoi.Ticks.Lattice

/-!
# The index and its bounded subdivision
-/

namespace Voronoi.Ticks

open Finset
open scoped Classical
noncomputable section

variable {x y z a b : ℝ} {i j k l u v q : ℤ} {m n h : ℕ}
variable {o w C D e r G : ℤ} {B : ℕ}

structure Index (q : ℤ) (n : ℕ) : Prop where
  low : 1099511627776*unit n ≤ q
  high : q < 2199023255552*unit n

def index (q : ℤ) := Nat.log 2 q.toNat - 40

theorem index_ok (p : 1099511627776 ≤ q) : Index q (index q) := by
  have l : 40 ≤ Nat.log 2 q.toNat := Nat.le_log_of_pow_le (by decide)
    (by norm_num; omega)
  have f := Nat.pow_log_le_self 2 (show q.toNat ≠ 0 by omega)
  have g := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q.toNat
  have u : 40 + index q = Nat.log 2 q.toNat := by unfold index; omega
  have v : 41 + index q = Nat.log 2 q.toNat + 1 := by omega
  rw [←u] at f
  rw [Nat.succ_eq_add_one,←v] at g
  rw [pow_add] at f g
  rw [show (2:ℕ)^40 = 1099511627776 by decide] at f
  rw [show (2:ℕ)^41 = 2199023255552 by decide] at g
  have a : (1099511627776:ℤ)*unit (index q) ≤ (q.toNat : ℤ) := by
    unfold unit
    exact_mod_cast f
  have b : (q.toNat : ℤ) < (2199023255552:ℤ)*unit (index q) := by
    unfold unit
    exact_mod_cast g
  exact ⟨by omega,by omega⟩

theorem residue (m n : ℕ) (e : m%h = n%h) (l : m < n) :
    m + h ≤ n := by
  have a : (h:ℤ) ∣ (n:ℤ)-m := by
    rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,←Int.natCast_emod,←Int.natCast_emod,e,
      sub_self,Int.zero_emod]
  have z := Int.le_of_dvd (by omega : (0:ℤ) < (n:ℤ)-m) a
  omega

/-- At one index take a common lower approximation to q. -/
def mesh (n : ℕ) := 32768*unit n
def bin (q : ℤ) (n : ℕ) := q / mesh n
def base (q : ℤ) (n : ℕ) := mesh n*bin q n

theorem mesh_pos (n : ℕ) : 0 < mesh n := mul_pos (by decide) (unit_pos n)

theorem base_bounds (q : ℤ) (n : ℕ) : base q n ≤ q ∧ q < base q n + mesh n := by
  have f := Int.emod_add_mul_ediv q (mesh n)
  have l := Int.emod_nonneg q (mesh_pos n).ne'
  have r := Int.emod_lt_of_pos q (mesh_pos n)
  unfold base bin
  omega

theorem Index.bin_range (u : Index q n) : 0 ≤ bin q n ∧ bin q n < 67108864 := by
  have b := base_bounds q n
  have h := unit_pos n
  constructor
  · exact Int.ediv_nonneg (by have := u.low; omega) (mesh_pos n).le
  apply lt_of_mul_lt_mul_left _ (mesh_pos n).le
  rw [← show base q n = mesh n*bin q n from rfl]
  have := u.high
  unfold mesh
  omega

theorem Index.approx (u : Index q n) :
    base q n ≤ q ∧ 33554432*q ≤ 33554433*base q n := by
  obtain ⟨l,r⟩ := base_bounds q n
  have h := u.low
  unfold mesh at r
  -- The leftmost bin starts at the lower end of the range.
  have b : 1099511627776*unit n ≤ base q n := by
    have d : 33554432 ≤ bin q n := by
      apply (Int.le_ediv_iff_mul_le (mesh_pos n)).mpr
      unfold mesh
      omega
    exact (le_of_eq (by unfold mesh; ring : 1099511627776*unit n = mesh n*33554432)).trans
      (mul_le_mul_of_nonneg_left d (mesh_pos n).le)
  exact ⟨l,by omega⟩

end
end Voronoi.Ticks
