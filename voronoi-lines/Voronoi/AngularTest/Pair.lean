import Voronoi.AngularTest.Slack

/-!
# Two small readings on a recurring short pair
-/

namespace Voronoi.AngularTest

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}
variable {u : Test p}
open Bend (Big Both reach)

def view (f : Model S p) (N : R3) (i : Finset S.label) := dist (normalAt f i) N

theorem paid (u : Test p) (f : Model S p) (mi : i ∈ S.M) :
    10^10*S.r i * radius u f true i ≤ reach f i 850 := by
  have h := S.positive_r _ mi
  rw [radius,Rings.error,mul_comm (1000*u.A),←mul_assoc,mul_assoc (10^10),
    mul_div_cancel₀ _ h.ne']
  linarith only [room_scale u f mi]

theorem tiny (mi : i ∈ S.M) (z : view f N i ≤ radius u f true i) :
    400000*S.r i*‖normal S i (f.R.x i)-N‖ ≤ reach f i 900 := by
  have h := (paid u f mi).trans (Bend.sooner f mi (by decide : (850:ℤ) ≤ 900))
  have a : ‖normal S i (f.R.x i)-N‖ ≤ radius u f true i := by
    rwa [←dist_eq_norm]
  linarith only [h,mul_le_mul_of_nonneg_left a (S.positive_r _ mi).le,
    mul_nonneg (S.positive_r _ mi).le (norm_nonneg (normal S i (f.R.x i)-N))]

structure Pair (u : Test p) (f : Model S p) (N : R3) (i j : Finset S.label) : Prop
    extends Both f i j where
  lower : view f N j ≤ radius u f true j
  upper : view f N i ≤ radius u f true i
  growth : error f true j < error f true i
  apart : Guard.band S i ≠ Guard.band S j

theorem pair (a : Both f i j) (v : Separated u f I) (mi : i ∈ I) (mj : j ∈ I)
    (low : view f N j ≤ radius u f true j) (high : view f N i ≤ radius u f true i)
    (w : error f true j < error f true i) : Pair u f N i j := by
  refine ⟨a,low,high,w,?_⟩
  intro h
  have d : i ≠ j := by rintro rfl; exact (lt_irrefl _ w)
  have z := v _ mi _ mj (Prod.ext a.pair h) d
  exact z.not_ge ((dist_triangle_right _ _ N).trans (add_le_add high low))

namespace Pair
variable (a : Pair u f N i j)
include a

theorem turn : S.r i*delta f false i j ≤ reach f i 850 := by
  have v := mul_le_mul_of_nonneg_left a.growth.le
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1000) u.pos.le)
  have h : delta f false i j ≤ 2*radius u f true i := by
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ N _).trans
      (add_le_add (by rw [←dist_eq_norm]; exact a.upper)
        (by rw [norm_sub_rev,←dist_eq_norm]; exact a.lower.trans v))
  have r := S.positive_r _ a.mem
  linarith only [paid u f a.mem,mul_le_mul_of_nonneg_left h r.le,
    mul_nonneg r.le (Dial.nonneg f false i j)]

theorem order : Guard.band S j < Guard.band S i :=
  lt_of_le_of_ne (a.toBoth.radius a.turn) a.apart.symm

theorem more : 1000*S.r j ≤ S.r i := by
  linarith only [Dial.band f a.later a.mem a.order,S.positive_r _ a.later]

theorem raised :
    reach f j 900 < 100000*S.r j*ShortPairs.angle S i j (f.R.x i) := by
  have h := Passes.raised f.measured (Bend.ready a.later a.second)
    (Bend.match_ready a.mem a.first a.pair.symm) (f.tiny_angle a.later) a.more
  rw [←(f.same_pair a.pair).1, ShortPairs.angle,norm_sub_rev] at h
  exact h

end Pair

end
end Voronoi.AngularTest
