import Voronoi.TurnKeys.Angles

/-!
# Small turns force growth of radii in reverse order
-/

namespace Voronoi.SlowTurns

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

variable (d₀ : Input S D c p) (s : Sizes M c K) (w : Gaps S.M p T V E L K)
include d₀ s w
variable (l₀ : e ∈ E) (m₀ : z ∈ E) (eq : V a e = V a z) (lt : j < i)
    (low : T.rad p e i ≤ M*Travel.scale S D (T.X i e))
include l₀ m₀ eq lt low

/-- Only the observation at the larger key distance needs to be
a small turn. The two edges can have different starting marks. -/
theorem rise : 10000000000000000*S.r (T.X i e) ≤ S.r (T.X j z) := by
  have v := w.pos z m₀ j
  have b : Travel.scale S D (T.X j z) ≤ 4000*T.rad p z j :=
    d₀.ratio _ (w.next m₀ j) _ (w.mem m₀) v
  have u : 10000000000000000*Travel.scale S D (T.X j z) ≤ Travel.scale S D (T.X i e) := by
    apply le_of_mul_le_mul_left _ s.positive
    linarith only [mul_le_mul_of_nonneg_left b s.positive.le,
      mul_le_mul_of_nonneg_right s.wide v.le,w.later a _ m₀ _ l₀ eq.symm j i lt,low,mul_pos s.positive v]
  unfold Travel.scale at u
  rw [← mul_div_assoc,div_le_div_iff₀ (S.positive_r _ (w.next m₀ j))
    (S.positive_r _ (w.next l₀ i))] at u
  apply le_of_mul_le_mul_left _ d₀.pos
  linarith only [u]

end
end Voronoi.SlowTurns
