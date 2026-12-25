import Voronoi.StationWalks.Signs

/-!
# Reading motion on either line at a shared vertex
-/

namespace Voronoi.StationWalks

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}

/-- The extra observation before i and the one between i and j let
one switch to either contact of the later edge. -/
theorem Signed.across (p : Signed T V E L σ) (w : Travel.Test S U)
    (l : x ∈ E) (r : y ∈ E) (eq : V a x = V a y) (start : 0 < i.val)
    (gap : i.val+1 < j.val) (b c : Bool) :
    Travel.read U (σ c) (contact T i x b) < Travel.read U (σ c) (contact T j y c) := by
  let k : Fin n := ⟨0,by omega⟩
  let t : Fin n := ⟨i.val+1,lt_trans gap j.isLt⟩
  have ki : k < i := start
  have it : i < t := Nat.lt_succ_self _
  have tj : t < j := gap
  have x₀ := p.gap a _ r _ l eq.symm _ _ ki
  have x₁ := p.gap a _ l _ r eq _ _ it
  have z : T.label x a = T.label y a := p.copies.fixed _ l r eq
  rw [z] at x₁
  have d := S.positive_d _ (p.outer _ l i).mem
  have v := Travel.other w x₀ x₁ (p.gap c _ r _ r rfl _ _ (ki.trans it))
    (p.gap c _ r _ r rfl _ _ tj) d (S.positive_d _ (p.outer _ r k).mem)
    (S.positive_d _ (p.outer _ r t).mem) (z:=T.label x b)
    (by rw [← z]; exact distance_le p.toSeen l i b a)
    (distance_le p.toSeen r k a c) (distance_le p.toSeen r t a c)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by norm_num) d)) v

end
end Voronoi.StationWalks
