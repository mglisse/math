import Voronoi.SlowTurns.Motion

/-!
# The pair of marks qualifies for directed station travel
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

variable (d₀ : Data S U D H M c p) (s : Sizes M c K) (w : Gaps S.M p T V E L K)
include d₀ s w
variable (l₀ : e ∈ E) (m₀ : z ∈ E) (eq : V a e = V a z) (lt : j < i)
    (low : T.rad p e i ≤ M*Travel.scale S D (T.X i e))
include l₀ m₀ eq lt low

theorem visit (hx : l ∈ T.X i e) (hy : l ∈ T.X j z) : Visit S H (T.X i e) (T.X j z) l := by
  have pi := w.next l₀ i
  have pj := w.next m₀ j
  have r := S.positive_r _ pi
  have y := mul_le_mul_of_nonneg_right s.large d₀.high.pos.le
  refine ⟨pi,pj,hx,hy,rise d₀.input s w l₀ m₀ eq lt low,?_,?_⟩
  · have v := motion d₀ s w l₀ m₀ eq lt low hx hy
    rw [Travel.scale,← mul_div_assoc,le_div_iff₀' r,dist_eq_norm] at v
    linarith only [v,d₀.cost,y,d₀.high.pos]
  linarith only [norm_sub_le (S.Q (T.X j z) l) (S.Q (T.X i e) l),
    d₀.high.box _ pi _ hx,d₀.high.box _ pj _ hy,d₀.cost,y,d₀.high.pos]

theorem advance (b : Runs S H (T.X i e) ((table S T).label e a) o) :
    Advance S (T.X i e) (T.X j z) ((table S T).label e a) o := by
  have h := seen w.toMarked
  have q : (table S T).label e a = (table S T).label z a := w.copies.fixed _ l₀ m₀ eq
  have u : (table S T).label e a ∈ T.X i e := StationWalks.touched h l₀ i a
  have v : (table S T).label e a ∈ T.X j z := by rw [q]; exact StationWalks.touched h m₀ j a
  exact ⟨w.next l₀ i,w.next m₀ j,u,v,b _ (visit d₀ s w l₀ m₀ eq lt low u v)⟩

end
end Voronoi.SlowTurns
