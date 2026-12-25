import Voronoi.NormalRows.Tags

/-!
# A graph test for the augmented normal position
-/

namespace Voronoi.NormalRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

variable (A₀ : Scheme d M c K) (d₀ : Data S U D H M c p) (w : Gaps S.M p T V E L K)

include A₀ d₀ in
theorem test (h L : ℕ) :
    LocalKeys.Test S.M p h L (length A₀ h) (cost A₀ L h) K := by
  intro Z β _ V E T size w
  obtain ⟨f,s⟩ := CoreTable.spaced (le_refl (length A₀ h) : 2*slots A₀ h ≤ length A₀ h)
  have pm : 0 < chosen A₀ h := Nat.add_pos_left (A₀.travel.pos _) _
  have sz : Fintype.card Tag * chosen A₀ h < slots A₀ h := Nat.lt_succ_self _
  refine LocalTilt.layers (fun e i => Fits S D H M p T e (f i))
    (fun e l i => supply d₀ w l (f i)) pm sz ?_
  intro F sub t a fit
  exact common A₀ d₀ (w.sub sub) size (t.trans f) (s.sub t).1 a fit

end
end Voronoi.NormalRows
