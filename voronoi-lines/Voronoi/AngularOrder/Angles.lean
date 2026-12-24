import Voronoi.AngularOrder.Outer

/-!
# The two possible readings in an angular annulus
-/

namespace Voronoi.AngularOrder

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
open AngularTest
variable {u : Test p} {v : Finset S.label → R3} {g : Canopy.Net R3}
variable {w : g.Cell → ℕ} {D₁ D₂ : ℕ}
variable {B₀ : g.Cell}

structure Accurate (u : Test p) (f : Model S p) (big : Bool) (N : R3)
    (i : Finset S.label) (x : S.label) (D : ℝ) : Prop where
  size : 2*u.A*error f big i ≤ tilt S N i x
  lower : D ≤ 10*tilt S N i x
  upper : tilt S N i x ≤ 10*D

theorem Accurate.gap (a : Accurate u f big N i x D) (b : Accurate u f big N j y E)
    (h : spacing u*D ≤ E) (l : 0 < D) : u.A*tilt S N i x < tilt S N j y := by
  linarith only [mul_le_mul_of_nonneg_right (large u) l.le,
    mul_le_mul_of_nonneg_left a.upper u.pos.le,b.lower,h,mul_pos u.pos l]

theorem long (a : Outer f big v N i D) (u : Test p) (mi : i ∈ S.M)
    (d : 10^6*u.A*error f big i ≤ D)
    (v₀ : dist (v i) (normalAt f i) ≤ 2*radius u f big i) (e : Bool) :
    Accurate u f big N i (f.R.atEnd e i) D := by
  unfold AngularTest.radius at v₀
  have b := Rings.change f e big mi
  have z := mul_le_mul_of_nonneg_right u.one (actual f big mi).le
  have h := dist_triangle (pole f e i) (normalAt f i) N
  have k := dist_triangle (v i) (normalAt f i) N
  have r := dist_triangle_left (normalAt f i) N (pole f e i)
  have w := dist_triangle_left (normalAt f i) N (v i)
  have l : tilt S N i (f.R.atEnd e i) = dist (pole f e i) N := rfl
  constructor <;> rw [l] <;> linarith only [d,v₀,b,z,h,k,r,w,a.lower,a.upper,a.pos,
    actual f big mi]

theorem short (a : Outer f true (normalAt f) N i D) (u : Test p) (mi : i ∈ S.M)
    (large : radius u f true i < AngularTest.view f N i) :
    Accurate u f true N i (f.R.x i) D := by
  have p := actual f true mi
  have d := mul_le_mul_of_nonneg_right u.one p.le
  unfold AngularTest.radius AngularTest.view at large
  have l : tilt S N i (f.R.x i) = dist (normalAt f i) N := rfl
  constructor <;> rw [l] <;> linarith only [d,p,large,a.lower,a.upper,a.pos]

theorem small (a : Outer f true (normalAt f) N i D) (b : Outer f true (normalAt f) N j E)
    (u : Test p) (mj : j ∈ S.M) (h : spacing u*D ≤ E)
    (y : AngularTest.view f N j ≤ radius u f true j) :
    u.A*radius u f true i < error f true j := by
  have r := u.pos
  have g := actual f true mj
  have z := mul_le_mul_of_nonneg_right u.one g.le
  unfold AngularTest.radius AngularTest.view at y
  have k : E ≤ 3000*u.A*error f true j := by linarith only [g,b.lower,y,z]
  apply lt_of_mul_lt_mul_left _ r.le
  unfold AngularTest.radius
  linarith only [mul_le_mul_of_nonneg_left a.size (pow_pos r 3).le,
    mul_le_mul_of_nonneg_right (beyond u) a.pos.le,mul_pos r g,h,k]

end
end Voronoi.AngularOrder
