import Voronoi.Propagation.Step

/-!
# Measuring the signed displacement along the line
-/

namespace Voronoi.Propagation

open Finset SpatialTree Exponent Canopy Watch Relation
open scoped Classical
noncomputable section

variable {ι : Type} {i j k : ι} {g : Net R3} {p q : ι → R3} {u v : Site R3}
variable {s e d : ι → ℝ} {a b B T ε : ℝ} {r : ι → ι → Prop}

def position (u : Site R3) (Z : R3) (ε : ℝ) (q : ι → R3) (i : ι) :=
  ε*(u.station (q i)-u.station Z)

theorem position_le (u : Site R3) (Z : R3) (a : |ε| = 1) (q : ι → R3) (i j) :
    |position u Z ε q i - position u Z ε q j| ≤ dist (q i) (q j) := by
  rw [position,position,← mul_sub,abs_mul,a,one_mul,sub_sub_sub_cancel_right,
    Site.station,Site.station,← inner_sub_right,dist_eq_norm]
  simpa only [u.unit,one_mul] using abs_real_inner_le_norm u.u (q i-q j)

def threshold (hard : Prop) (B : ℝ) := if hard then -(B/2000) else 10^4 * B

theorem threshold_size (hard : Prop) (b : 0 < B) :
    |threshold hard B| ≤ 10^4 * B := by
  unfold threshold
  split <;> rw [abs_le] <;> constructor <;> linarith only [b]

variable {X A : Sphere u} {D L : ℝ} {hard : Prop}

def Push (X A : Sphere u) (v : Site R3) (B D : ℝ) :=
  10^6 * X.len v ≤ B ∧ |read A.n v| ≤ 3 * D ∧
  B * D ≤ 32 * inner ℝ (A.n-X.n) (perp v X.q)

theorem local_test (c : Input X v B L D) (t : Turn X A v L D ε)
    (strong : hard → Push X A v B D)
    (room : B + |ε*A.shift X.q| ≤ 1000*A.r*L) :
    ε*A.shift X.q ≤ threshold hard B := by
  rw [abs_mul,t.sign,one_mul] at room
  unfold threshold
  split
  next h =>
    obtain ⟨b,k,d⟩ := strong h
    exact c.strong t b k d room
  exact c.upper t room

end
end Voronoi.Propagation
