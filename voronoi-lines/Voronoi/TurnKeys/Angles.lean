import Voronoi.TurnKeys.Large

/-!
# The large turns pass the local angular test
-/

namespace Voronoi.TurnKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

variable (d₀ : Input S D c p) (s : Sizes M c K) (w : Gaps S.M p T V E L K)
include d₀ s w

theorem field (pos : ∀ i, 0 < (t i).val) (big : ∀ e ∈ E, ∀ i, Wide S D M p T e (t i)) :
    AngularRows.Field (table S (T.pick t)) V E L (K/4) D c := by
  refine ⟨seen (w.toMarked.pick t),fun e l i => far d₀ s w l (pos i) (big _ l i),
    fun _ e l z m eq i => close d₀ s w l m eq (pos i) (big _ l i),?_⟩
  intro a e l z m eq i j lt
  have v := (compare d₀ s w l (pos i) (big _ l i)).2
  have f := (compare d₀ s w m (pos j) (big _ m j)).1
  change K/4*AngularRows.angle (table S T) e (t i) ≤ AngularRows.angle (table S T) z (t j)
  linarith only [mul_le_mul_of_nonneg_left v (zero_le_one.trans s.one),
    w.later a _ l _ m eq _ _ (t.strictMono lt),f]

end
end Voronoi.TurnKeys
