import Voronoi.SlabWalk.Adjacent

/-!
# Chaining comparisons through either endpoint
-/

namespace Voronoi.SlabWalk

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression ForwardFeet PlaneCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

theorem travel (q : Valid T V E L K) (g : Scale c η) (h : 1 ≤ η*K)
    (p : Short T E η) (unit : ‖N‖ = 1) (w : Advance T E η N)
    (steps : Walk V E x k y) (gap : i.val + k < j.val) (o u : Bool) :
    inner ℝ (contact T i x o) N < inner ℝ (contact T j y u) N := by
  induction steps generalizing j u with
  | start m =>
    exact adjacent q g h p unit w (a:=false) m m rfl (show i < j from gap) o u
  | @next n y z a t same m ih =>
    let l : Fin _ := (⟨i.val+n+1,lt_trans gap j.isLt⟩ : Fin _)
    have low : i.val + n < l.val := Nat.lt_succ_self _
    have high : l < j := gap
    exact (ih low false).trans (adjacent q g h p unit w t.last m same high false u)

theorem separated (q : Valid T V E L K) (g : Scale c η) (h : 1 ≤ η*K)
    (p : Short T E η) (unit : ‖N‖ = 1) (w : Advance T E η N)
    (t : Fin b ↪o Fin n) (gap : ∀ ⦃i j⦄, i < j → (t i).val+k < (t j).val) :
    Separated (T.pick t) V E N k :=
  fun _ _ f i j l => travel (T:=T) (i:=t i) (j:=t j) q g h p unit w f (gap l)

end
end Voronoi.SlabWalk
