import Voronoi.SlowTurns.Reverse

/-!
# Small-turn cost with fixed signs on both sides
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
variable (low : ∀ e ∈ E, ∀ i, T.rad p e i ≤ M*Travel.scale S D (T.X i e))
    (ok : ∀ e ∈ E, ∀ i a, Runs S H (T.X i e) ((table S T).label e a) (σ a))
include d₀ s w low

include ok in
theorem stages [Fintype Z] (A : OpposedRows.Plan d) (size : Size Z h) (many : A.length h ≤ n) :
    ThinAt V E (A.cost L h) :=
  A.pay (signed d₀ s w low ok) d₀.high.cap size many fun _ =>
    ⟨⟨D,d₀.high⟩,gaps d₀ s w low⟩

end
end Voronoi.SlowTurns
