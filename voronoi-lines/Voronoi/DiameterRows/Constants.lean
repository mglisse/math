import Voronoi.DiameterRows.Test

/-!
# First choose the angular scale, then the vertical mesh and finally the gap
-/

namespace Voronoi.DiameterRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

open Filter

/-- All accuracy choices precede the choice of the gap in key distances. -/
theorem constants (d : ℕ) (pc : 0 < c) (sc : c ≤ 1) (g : 1 ≤ G) :
    ∃ M γ ξ R K b, PoleRows.Setup d M γ ξ R K b ∧ ShortTurns.Setup M c K G γ ∧ G ≤ K/4 := by
  let M := 10000/c
  have large : 10000 ≤ c*M := by
    unfold M
    rw [mul_div_cancel₀ _ pc.ne']
  have pm : 0 < M := by unfold M; positivity
  have big : 10000 ≤ M := large.trans (mul_le_of_le_one_left pm.le sc)
  let γ := c/1000000
  have pos : 0 < γ := by unfold γ; positivity
  have small : γ ≤ 1/16 := by unfold γ; linarith only [sc]
  have high : 1 ≤ 4*PoleRows.bound M := by unfold PoleRows.bound; linarith only [pm]
  obtain ⟨ξ,R,b,t⟩ := HighBlocks.uniform d high pos small
  suffices ∀ᶠ K : ℝ in atTop, PoleRows.Setup d M γ ξ R K b ∧ ShortTurns.Setup M c K G γ ∧
      G ≤ K/4 by
    obtain ⟨K,h⟩ := this.exists
    exact ⟨M,γ,ξ,R,K,b,h⟩
  filter_upwards [eventually_ge_atTop (100000000000000000000*M),eventually_ge_atTop (4*G),
    eventually_ge_atTop (32000*R*M),eventually_ge_atTop (100000*M/ξ),
    eventually_ge_atTop (100000000*M*G),eventually_ge_atTop (100000000*M/c)]
    with K w a r p j k
  exact ⟨⟨t,by linarith only [small],by linarith only [big,w],r,(div_le_iff₀' t.pos).mp p⟩,
    ⟨⟨pc,sc,large,w⟩,g,j,(div_le_iff₀' pc).mp k,pos,by unfold γ; linarith⟩,
    by linarith only [a]⟩

end
end Voronoi.DiameterRows
