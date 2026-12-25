import Voronoi.DiameterRows.Constants

/-!
# The constants depend only on the exposure parameter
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

theorem build (d : ℕ) : Nonempty (Scheme d) := by
  obtain ⟨c₀,v,a⟩ := AngularRows.graph
  let c := min c₀ 1
  have pc := lt_min v zero_lt_one
  obtain ⟨G,g,u⟩ := a c pc (min_le_left _ _)
  obtain ⟨b,J,_,angular⟩ := u d
  obtain ⟨M,γ,ξ,R,K,t,h,r,s⟩ := constants d pc (min_le_right _ _) g
  obtain ⟨k,code,f⟩ := mesh R3 (PoleRows.bound M) (div_pos h.vertical.pos (by norm_num : (0:ℝ) < 4))
  exact ⟨⟨M,c,K,G,γ,ξ,R,t,h,r,s,b,J,angular,k,code,f⟩⟩

end
end Voronoi.DiameterRows
