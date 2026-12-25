import Voronoi.ShortTurns.Setup
import Voronoi.SlowTurns.Rise
import Voronoi.PoleRows.Pole

/-!
# The angle from the new core is comparable to the key distance
-/

namespace Voronoi.ShortTurns

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

variable (d₀ : PoleRows.Region S M p) (com : Breadth.Common S c)
    (s : Setup M c K G γ) (w : Gaps S.M p T V E L K)
include d₀ s w
variable (m₀ : e ∈ E) (lt : j < i)
include m₀ lt

theorem upper : angle S T e j i ≤ 25000*T.rad p e i := by
  have v := (le_mul_of_one_le_left (w.pos _ m₀ j).le s.size.one).trans
    (w.later false _ m₀ _ m₀ rfl j i lt)
  rw [angle,← dist_eq_norm]
  linarith only [v,w.pos _ m₀ i,distance d₀ w m₀ i,distance d₀ w m₀ j,
    dist_triangle_right (head S T e i) (head S T e j) (p (T.C e))]

variable (low : PoleRows.Narrow S M p T e i)
include low com

theorem forced : 1 ≤ 1000*S.r (T.X i e)*angle S T e j i := by
  have far := SlowTurns.rise (input d₀ com) s.size w m₀ m₀ (a:=false) rfl lt low
  have v := seen w.toMarked
  have l : (T.l e).1 ∈ T.X i e := (v.outer _ m₀ i).left
  have r : (T.l e).1 ∈ T.X j e := (v.outer _ m₀ j).left
  exact motion (w.next m₀ i) l (w.next m₀ j) r (d₀.diam _ (w.next m₀ i)).1 far
    (d₀.box _ (w.next m₀ i)) (d₀.box _ (w.next m₀ j) _ r)

theorem lower : T.rad p e i ≤ 2000*M*angle S T e j i := by
  have h := PoleRows.turn (w.next m₀ i) low
  have p := w.pos _ m₀ i
  have z : 0 ≤ angle S T e j i := norm_nonneg _
  linarith only [mul_le_mul_of_nonneg_right (forced d₀ com s w m₀ lt low) p.le,
    mul_le_mul_of_nonneg_right h z]

end
end Voronoi.ShortTurns
