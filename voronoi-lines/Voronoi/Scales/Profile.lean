import Voronoi.Breadth.Reserve
import Voronoi.Bundle.Stretch

/-!
# A transverse unit depending on the pressure scale
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {α ι : Type} {a : ℝ → ℝ} {K L B C D E R r s t u v b c d h k w δ ε η θ τ : ℝ}
variable {X Y Z U V N Q O : R3} {A : Finset R3} {g : Grid A} {l m n i j : ℕ}

/-- Over a fixed factor range of positive t, a(t) is comparable.
The effective diameter at this scale is t*a(t). -/
structure Law (K : ℝ) (a : ℝ → ℝ) : Prop where
  pos : ∀ ⦃t⦄, 0 < t → 0 < a t
  mono : ∀ ⦃t s⦄, 0 < t → t ≤ s → a t ≤ a s
  twice : ∀ ⦃t⦄, 0 < t → a (2*t) ≤ K * a t

structure Full (K : ℝ) (a : ℝ → ℝ) : Prop extends Law K a where
  low : ∀ b : ℝ, 0 < b → ∃ t > 0, a t ≤ b
  high : ∀ b : ℝ, 0 < b → ∃ t > 0, b ≤ a t

def diam (a : ℝ → ℝ) (t : ℝ) := t * a t

namespace Law
variable (p : Law K a)
include p

theorem unit : 1 ≤ K := by
  have t := p.pos (by norm_num : (0:ℝ) < 1)
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact
    (p.mono zero_lt_one (by norm_num : (1:ℝ) ≤ 2*1)).trans (p.twice zero_lt_one)) t

theorem width (r : 0 < t) : 0 < diam a t := mul_pos r (p.pos r)

theorem grow (r : 0 < t) (h : t ≤ s) : diam a t ≤ diam a s :=
  mul_le_mul h (p.mono r h) (p.pos r).le (r.le.trans h)

theorem order (r : 0 < t) (h : diam a s ≤ diam a t) : s ≤ t := by
  by_contra! e
  exact h.not_gt (lt_of_lt_of_le (mul_lt_mul_of_pos_right e (p.pos r))
    (mul_le_mul_of_nonneg_left (p.mono r e.le) (r.trans e).le))

theorem ratio (r : 0 < t) (e : 1 ≤ B) (h : B*t ≤ s) : B*diam a t ≤ diam a s := by
  have l := (le_mul_of_one_le_left r.le e).trans h
  rw [diam,← mul_assoc]
  exact mul_le_mul h (p.mono r l) (p.pos r).le (r.le.trans l)

theorem iter (r : 0 < t) (m : ℕ) : a (2^m*t) ≤ K^m*a t := by
  have k := zero_le_one.trans p.unit
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc K]
    exact (p.twice (by positivity)).trans (mul_le_mul_of_nonneg_left ih k)

end Law

/-- The factor involved in passing from t to B*t is uniform in a. -/
theorem factor (K B : ℝ) : ∃ L ≥ 1, ∀ {a : ℝ → ℝ}, Law K a →
    ∀ ⦃t s : ℝ⦄, 0 < t → 0 < s → s ≤ B*t → a s ≤ L*a t := by
  obtain ⟨m,z⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ) < 2)
  refine ⟨max 1 (K^m),le_max_left ..,?_⟩
  intro a p t s r u h
  exact (p.mono u (h.trans (mul_le_mul_of_nonneg_right z.le r.le))).trans
    ((p.iter r m).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (p.pos r).le))

end
end Voronoi.Scales
