import Voronoi.TurnStars.Readings

/-!
# Two consequences of a narrow group of readings
-/

namespace Voronoi.TurnStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StarAnnuli
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {s : Fin n → Z → ℝ}
variable {g : ℝ} {f : Fin b → Fin n} {k' : Fin n}

namespace Run

variable (p : Run T V E L w s g G δ)
include p

theorem poles (h : Sizes g G K A δ) (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z)
    (r : Ranges s V E e K l k' f) (i) :
    ‖normalAt T l e-normalAt T l z‖ ≤ 10*δ*change T e (f i) l := by
  have pos := mul_pos (zero_lt_one.trans_le h.large) p.pos
  have b := p.spread h m m (a:=false) rfl r i
  have d := p.spread h m u eq r i
  have t := norm_sub_le_norm_sub_add_norm_sub (normalAt T l e) (normalAt T k' e)
    (normalAt T l z)
  rw [norm_sub_rev (normalAt T k' e)] at t
  apply le_of_mul_le_mul_left _ pos
  linarith only [mul_le_mul_of_nonneg_left t pos.le,b,d,
    mul_le_mul_of_nonneg_right h.close (p.positive m r i).le,p.positive m r i]

/-- At the pole the full diameter, measured in angular units, is
small even when the observation contributing a new angle is earlier. -/
theorem pole_width (h : Sizes g G K A δ) (m : e ∈ E)
    (r : Ranges s V E e K l k' f) (i) :
    w (T.X l e) ≤ radius T l e * (δ*change T e (f i) l) := by
  have a := p.spread h m m (a:=false) rfl r i
  have v := (p.step false _ m _ m rfl _ _ r.diff).move
  have t := mul_pos (zero_lt_one.trans_le h.large) p.pos
  apply le_of_mul_le_mul_left _ (mul_pos p.pos t)
  linarith only [mul_le_mul_of_nonneg_left v t.le,mul_le_mul_of_nonneg_left a (p.rad m l).le,
    mul_le_mul_of_nonneg_right h.angle (mul_pos (p.rad m l) (p.positive m r i)).le]

/-- A spatial scale that can be used to bound errors measured from
any earlier pair on an incident edge. -/
theorem usable (h : Sizes g G K A δ) (m : e ∈ E)
    (r : Ranges s V E e K l k' f) (i)
    (band : l < f i → radius T l e ≤ 2*radius T (f i) e) :
    ∃ j, w (T.X j e) ≤ G*(radius T (f i) e * (δ*change T e (f i) l)) := by
  rcases lt_trichotomy (f i) l with lt|eq|lt
  · refine ⟨f i,le_of_mul_le_mul_left ?_ p.pos⟩
    have d := (p.step false _ m _ m rfl _ _ lt).move
    change g*w (T.X (f i) e) ≤ 4*radius T (f i) e*change T e (f i) l at d
    linarith only [d,mul_le_mul_of_nonneg_right h.base
      (mul_pos (p.rad m (f i)) (p.positive m r i)).le]
  · have a := r.pos i
    rw [eq,gap,dist_self] at a
    exact (lt_irrefl _ a).elim
  refine ⟨l, (p.pole_width h m r i).trans ?_⟩
  rw [← mul_assoc G]
  exact mul_le_mul_of_nonneg_right
    ((band lt).trans
      (mul_le_mul_of_nonneg_right h.high (p.rad m (f i)).le))
    (mul_pos h.pos (p.positive m r i)).le

end Run

end
end Voronoi.TurnStars
