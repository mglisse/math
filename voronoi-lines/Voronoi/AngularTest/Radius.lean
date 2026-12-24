import Voronoi.AngularTest.Signal
import Voronoi.AngularTest.Choose

/-!
# The common cylinder radius and the ordinary reading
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

/-- In a wide group use a single cylinder for all observations.
The other group never uses this parameter. -/
def Room (u : Test p) (f : Model S p) (I : Finset (Finset S.label)) (O : R3) (H : ℝ) :=
  (∀ i ∈ I, Within f O i) ∨ ∃ T, H = 3*u.A*T ∧ ∀ i ∈ I, Wide f O T i

theorem room (u : Test p) (v : Place f I O) : ∃ H, Room u f I O H := by
  rcases v.position with z|⟨t,z⟩
  · exact ⟨0,.inl z⟩
  exact ⟨_,.inr ⟨t,rfl,z⟩⟩

theorem wide (u : Test p) (a : S.Hit i x y) (z : Wide f O T i)
    (l : u.A * (3*u.A*T) * length S i x y ≤ (S.r i * tilt S N i x)^2) :
    Valid u S O N (3*u.A*T) i x y := by
  have t := (f.pt a.mem).trans z.2.1
  rcases le_total (S.r i * tilt S N i x) (3*u.A*T) with g|g
  · exact .inr ⟨(Rings.far a.mem z true a.left).1.trans
      (by linarith only [mul_le_mul_of_nonneg_right u.one t.le]),g,l⟩
  left
  intro k m
  have w := (Rings.far a.mem z true (a.mem_of m)).1
  linarith only [mul_le_mul_of_nonneg_left w u.pos.le,g]

theorem standard (a : S.Hit i x y) (w : Room u f I O H) (mi : i ∈ I)
    (t : 2*u.A*size f big i ≤ S.r i*tilt S N i x) :
    Valid u S O N H i x y := by
  rcases w with r|⟨T,rfl,r⟩
  · left
    intro k m
    linarith only [mul_le_mul_of_nonneg_left (Rings.near a.mem (r _ mi) big (a.mem_of m)) u.pos.le,
      t,mul_pos u.pos (Rings.positive f big i)]
  apply wide u a (r _ mi)
  have g := (Rings.far a.mem (r _ mi) big a.left).2
  have v := mul_le_mul_of_nonneg_left (Aspect.span a.mem a.left a.right)
    ((f.pt a.mem).trans (r _ mi).2.1).le
  have d := pow_le_pow_left₀ (by have := u.pos; have := Rings.positive f big i; positivity) t 2
  unfold ShortPairs.length
  linarith only [d,mul_le_mul_of_nonneg_left (v.trans g) (sq_nonneg u.A),
    sq_nonneg (u.A * size f big i)]

theorem regular (a : S.Hit i x y) (w : Room u f I O H) (mi : i ∈ I) (mk : k ∈ S.M)
    (t : 2*u.A*error f big i ≤ tilt S (normalAt f k) i x) :
    Reading u S O (normalAt f k) H i x y := by
  have r := S.positive_r _ a.mem
  have v := f.group.cap _ a.mem _ a.left _ mk _ (role f mk false)
  refine ⟨a,(mul_pos (mul_pos (by norm_num) u.pos) (actual f big a.mem)).trans_le t,
    by rw [tilt,dist_eq_norm]; exact v,standard (big:=big) a w mi ?_⟩
  have h := mul_le_mul_of_nonneg_right t r.le
  rw [mul_assoc, Rings.error,div_mul_cancel₀ _ r.ne'] at h
  rwa [mul_comm (S.r i)]

end
end Voronoi.AngularTest
