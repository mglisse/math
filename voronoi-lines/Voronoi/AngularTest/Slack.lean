import Voronoi.AngularTest.Radius
import Voronoi.Views.Origin

/-!
# Slack in the pressure of an earlier observation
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

def radius (u : Test p) (f : Model S p) (big : Bool) (i : Finset S.label) :=
  1000*u.A * error f big i

def Separated (u : Test p) (f : Model S p) (I : Finset (Finset S.label)) :=
  Views.Apart I (fun i => (f.R.short i, Guard.band S i)) (normalAt f) (radius u f true)

theorem Separated.sub (v : Separated u f I) (j : I₁ ⊆ I) : Separated u f I₁ :=
  fun _ m _ n => v _ (j m) _ (j n)

theorem room_scale (u : Test p) (f : Model S p) (mi : i ∈ S.M) :
    10^13*u.A * size f true i ≤ reach f i 850 := by
  apply (mul_le_mul_of_nonneg_right u.room (Rings.positive f true i).le).trans
  unfold Rings.size reach
  rw [←Ticks.add,Ticks.le]
  have := f.enough mi
  have := f.high mi
  unfold Bend.level
  change _ + (_ + 540 * f.q i / 1000) ≤ _
  omega

theorem allowance (u : Test p) (f : Model S p) (mi : i ∈ S.M) :
    10^13*u.A * size f true i ≤ reach f i 900 :=
  (room_scale u f mi).trans (Bend.sooner f mi (by decide : (850:ℤ) ≤ 900))

theorem narrow (u : Test p) (mi : i ∈ S.M) (h : Big f i) :
    128*u.A*Soft.size S i (f.R.x i) (f.R.y i) ≤ f.len i := by
  rw [(f.chord mi).first]
  have v := (mul_le_mul_of_nonneg_left (Rings.above f true mi)
    (show 0 ≤ 10^13*u.A from mul_nonneg (by norm_num) u.pos.le)).trans (allowance u f mi)
  have w := mul_le_mul_of_nonneg_right v (Partner.width_zero f i)
  apply le_of_mul_le_mul_left _ (S.positive_d _ mi)
  change _ * (_ * _ * f.width i) ≤ _
  linarith only [w,Bend.width mi h,mul_nonneg (Bend.pos f i 900).le (Partner.width_zero f i)]

theorem cylinder (u : Test p) (mi : i ∈ S.M) (z : Wide f O T i) :
    12*10^10*u.A*(3*u.A*T)*f.len i ≤ (reach f i 900)^2 := by
  have a : T*f.len i ≤ size f true i ^ 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [Dial.short f mi,f.pl mi] : f.len i ≤ S.d i)
      ((f.pt mi).trans z.2.1).le).trans ((Rings.far mi z true (role f mi false)).2)
  have h := u.pos
  have w := Rings.positive f true i
  have d := pow_le_pow_left₀ (by positivity) (allowance u f mi) 2
  linarith only [d,mul_le_mul_of_nonneg_left a (sq_nonneg u.A),sq_nonneg (u.A*size f true i)]

theorem previous (u : Test p) (mi : i ∈ S.M) (z : Within f O i) :
    10^9*u.A*(‖f.pos i-O‖+f.len i) ≤ reach f i 900 := by
  have a : dist (f.pos i) O ≤ size f true i := Rings.near mi z true (role f mi false)
  rw [←dist_eq_norm]
  have l : f.len i ≤ size f true i :=
    (by linarith only [Dial.short f mi,f.pl mi] : f.len i ≤ S.d i).trans (Rings.above f true mi)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add a l) u.pos.le,allowance u f mi,
    mul_pos u.pos (Rings.positive f true i)]

end
end Voronoi.AngularTest
