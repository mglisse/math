import Voronoi.OpposedRows.Projection

/-!
# A constant number of rows for contacts traveling apart
-/

namespace Voronoi.OpposedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

variable {R : TestGraph S 0} {z₀ : R.edge → Z}

def fee (L : ℕ) := (L+1)^2 * (16*2)

theorem opposed (test : RisingRows.Test d 0 b) (p : Signed T V E L σ)
    (u : High S U D) (g : Gaps T V E) (opp : σ true ≠ σ false)
    (many : StationWalks.span (b+1) 4 ≤ n) : ThinAt V E (fee L) := by
  obtain ⟨t,a,c⟩ := pick p u.cap g many
  exact sparse test (p.toSeen.pick t) u a c opp

/-- Only the exposure parameter influences the number of rows. The
cardinality of the label set and the number of copies are unrestricted. -/
theorem graph (d : ℕ) :
    ∃ b, 0 < b ∧ ∀ {S : Sample R3 (some d)} {Z β : Type} {L n : ℕ}
      {T : Table S Z n} {V : Bool → Z → β} {E : Finset Z} {σ : Bool → Bool}
      {U : R3} {D : ℝ}, Signed T V E L σ → High S U D → Gaps T V E →
      σ true ≠ σ false → b ≤ n → ThinAt V E (fee L) := by
  obtain ⟨b,_,test⟩ := RisingRows.test d 0
  refine ⟨StationWalks.span (b+1) 4,Nat.succ_pos _,?_⟩
  intro S Z β L n T V E σ U D p u g
  exact opposed test p u g

end
end Voronoi.OpposedRows
