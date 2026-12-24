import Voronoi.Ticks.Paint

/-!
# The spacing and decoding rules for the two upper levels
-/

namespace Voronoi.Ticks

open Finset
open scoped Classical
noncomputable section

variable {x y z a b : ℝ} {i j k l u v q : ℤ} {m n h : ℕ}
variable {o w C D e r G : ℤ} {B : ℕ}
variable {ι : Type} {I J : Finset ι} {s t : ι} {Q d : ι → ℤ}

def W (d q o : ℤ) := level (index q) d o
def U (d q o : ℤ) := W d q o + (39*base q (index q) + 39)/40

theorem Index.large (u : Index q n) : 1099511627776 ≤ q := by
  have := unit_pos n
  have := u.low
  omega

theorem w_bounds (p : Index q (index q)) (D o : ℤ) :
    q < 17179869184*(W D q o-D) ∧ 16777216*(W D q o-D) < q := spacing p D o

theorem u_bounds (p : Index q (index q)) (D o : ℤ) :
    97*q < 100*(U D q o-D) ∧ 100*(U D q o-D) < 98*q := by
  have := p.approx
  have := p.large
  have := w_bounds p D o
  unfold U
  omega

theorem Chart.matching (p : Chart I Q d o) (a : s ∈ I) (b : t ∈ I)
    (e : W (d s) (Q s) o = W (d t) (Q t) o) : index (Q s) = index (Q t) := by
  rcases lt_trichotomy (index (Q s)) (index (Q t)) with r|r|r
  · exact (unequal (p.free s a) (p.far s a t b r) e.symm).elim
  · exact r
  exact (unequal (p.free t b) (p.far t b s a r) e).elim

theorem Chart.decode (p : Chart I Q d o) (a : s ∈ I) (b : t ∈ I)
    (e : W (d s) (Q s) o = W (d t) (Q t) o) : U (d s) (Q s) o = U (d t) (Q t) o := by
  unfold U base
  rw [e,p.bins s a t b,p.matching a b e]

theorem Chart.close (p : Chart I Q d o) (a : s ∈ I) (b : t ∈ I)
    (e : index (Q s) = index (Q t)) : 33554432*Q s ≤ 33554433*Q t := by
  have g : base (Q s) (index (Q s)) = base (Q t) (index (Q t)) := by
    unfold base
    rw [p.bins s a t b,e]
  have := (p.good s a).approx
  have := (p.good t b).approx
  omega

theorem Chart.distant (p : Chart I Q d o) (a : s ∈ I) (b : t ∈ I)
    (e : index (Q s) < index (Q t)) : 10^25*Q s < Q t :=
  bigger (p.good s a) (p.good t b) (p.far s a t b e)

/-- At the same index, distinct retained levels force a large diameter gap. -/
theorem Chart.gap (p : Chart I Q d o) (a : s ∈ I) (b : t ∈ I)
    (e : index (Q s) = index (Q t))
    (l : W (d s) (Q s) o < W (d t) (Q t) o) :
    d s + 1000*Q s < d t := by
  have z := p.mults s a t b
  unfold W at l
  rw [←e] at z l
  have g := direct z l
  unfold period at g
  have := limits (index (Q s)) (d s) o
  have := limits (index (Q s)) (d t) o
  have := (p.good s a).high
  have := unit_pos (index (Q s))
  omega

theorem Chart.skip (p : Chart I Q d o) (a : s ∈ I) (b : t ∈ I)
    (e : index (Q t) ≤ index (Q s))
    (l : W (d s) (Q s) o < W (d t) (Q t) o) :
    W (d s) (Q s) o < d t - 32 := by
  rcases e.eq_or_lt with r|r
  · have := p.gap a b r.symm l
    have := w_bounds (p.good s a) (d s) o
    have := (p.good s a).large
    omega
  exact lower_scale (p.free t b) (p.far t b s a r) l.le

theorem Chart.spread (p : Chart I Q d o) (a : s ∈ I) (e : index (Q s) ≤ index (Q t))
    (l : W (d s) (Q s) o < W (d t) (Q t) o) :
    Q s < 17592186044416*(W (d t) (Q t) o - W (d s) (Q s) o) := by
  have z := grid_gap e l
  have := (p.good s a).high
  have := unit_pos (index (Q s))
  unfold W
  omega

end
end Voronoi.Ticks
