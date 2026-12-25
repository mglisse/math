import Voronoi.DiameterRows.Short

/-!
# The common mesh suffices for the long-chord test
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

variable (A : Scheme d) (d₀ : PoleRows.Region S A.M p) (com : Breadth.Common S A.c)
    (w : Gaps S.M p T V E L A.K)

include d₀ w

theorem group {u : Color A} (fit : ∀ e ∈ E, ∀ i, Fits A S p T e i (some (false,u))) :
    PoleRows.Group S p T A.M A.γ A.ξ E := by
  refine ⟨fun _ m i => (fit _ m i).1,fun _ m i => (fit _ m i).2.2,?_⟩
  intro e l i x m j
  have v := fit x m j
  have z := fit e l i
  have eq := v.2.1.trans z.2.1.symm
  have b : A.ξ/4 ≤ A.ξ/2 := by linarith only [A.high.vertical.pos]
  refine ⟨v.1,Scheme.close ?_ ?_ (congrArg Prod.fst eq),?_,?_⟩
  · linarith only [PoleRows.size d₀ w m v.1]
  · linarith only [PoleRows.size d₀ w l z.1]
  · exact (Scheme.close (feet A d₀ w m j).1 (feet A d₀ w l i).1
      (congrArg (fun c => c.2.1) eq)).trans_le b
  · exact (Scheme.close (feet A d₀ w m j).2 (feet A d₀ w l i).2
      (congrArg (fun c => c.2.2) eq)).trans_le b

end
end Voronoi.DiameterRows
