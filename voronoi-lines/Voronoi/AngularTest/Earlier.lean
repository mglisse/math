import Voronoi.AngularTest.Pair

/-!
# The earlier observation supplies the missing margin in both tests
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

namespace Pair
variable (a : Pair u f N i j)
include a

theorem radius_le : S.r j ≤ S.r i := by
  linarith only [a.more,S.positive_r _ a.later]

theorem low :
    400000*S.r j*‖normal S j (f.R.x i)-N‖ ≤ reach f j 900 := by
  rw [(f.same_pair a.pair).1]
  exact tiny a.later a.lower

/-- This estimate permits comparison across rows of different
edges by using every other row. -/
theorem gain : error f true j < view f N i := by
  have v := (Views.gap (t:=fun j => reach f j 900) a.later a.raised a.low).1
  have h : 200000*S.r j * error f true j ≤ reach f j 900 := by
    rw [Rings.error,mul_assoc,mul_div_cancel₀ _ (S.positive_r _ a.later).ne']
    linarith only [allowance u f a.later,
      mul_le_mul_of_nonneg_right u.one (Rings.positive f true j).le,
      Rings.positive f true j]
  unfold view
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_left (h.trans_lt v) (mul_nonneg (by norm_num)
    (S.positive_r _ a.later).le)

theorem origin (z : Within f O j) :
    u.A*(‖f.pos i-O‖+f.len i) ≤ S.r i*view f N i := by
  have d := previous u a.later z
  unfold Model.pos Model.len at d
  rw [←(f.same_pair a.pair).1,←(f.same_pair a.pair).2] at d
  unfold view
  rw [dist_eq_norm]
  exact Views.origin (t:=fun j => reach f j 900) (a.toBoth.clear a.turn).toSeen a.raised a.low a.radius_le u.pos.le d
    (narrow u a.mem a.first)

theorem inside (z : Wide f O T j) :
    u.A*(3*u.A*T)*f.len i ≤ (S.r i*view f N i)^2 := by
  have d := cylinder u a.later z
  unfold Model.len at d
  rw [←(f.same_pair a.pair).1,←(f.same_pair a.pair).2] at d
  have v := u.pos
  have t := (f.pt a.later).trans z.2.1
  unfold view
  rw [dist_eq_norm]
  exact Views.cylinder (t:=fun j => reach f j 900) (a.toBoth.clear a.turn).toSeen a.raised a.low a.radius_le
    (Bend.pos f j 900).le v.le (by positivity) d

theorem admissible (w : Room u f I O H) (mi : i ∈ I) (mj : j ∈ I) :
    Valid u S O N H i (f.R.x i) (f.R.y i) := by
  rcases w with r|⟨T,rfl,r⟩
  · left
    intro z h
    apply le_trans _ (a.origin (r _ mj))
    apply mul_le_mul_of_nonneg_left _ u.pos.le
    rw [←dist_eq_norm]
    have g : dist (S.Q i z) (f.pos i) ≤ f.len i := by
      rcases h with rfl|rfl
      · exact Scene.end_dist f i false
      exact Scene.end_dist f i true
    linarith only [g,dist_triangle (S.Q i z) (f.pos i) O]
  exact wide u (f.chord a.mem).hit (r _ mi) (a.inside (r _ mj))

omit a in
theorem read (a : Pair u f (normalAt f k) i j) (mk : k ∈ S.M) (w : Room u f I O H)
    (mi : i ∈ I) (mj : j ∈ I) :
    Reading u S O (normalAt f k) H i (f.R.x i) (f.R.y i) := by
  refine ⟨(f.chord a.mem).hit,(actual f true a.later).trans a.gain,?_,a.admissible w mi mj⟩
  rw [tilt,dist_eq_norm]
  exact f.group.cap _ a.mem _ (role f a.mem false) _ mk _ (role f mk false)

end Pair

end
end Voronoi.AngularTest
