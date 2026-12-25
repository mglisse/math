import Voronoi.ShortCore.Sampling
import Voronoi.LocalRings.Strong

/-!
# A local annulus test with a constant scale factor
-/

namespace Voronoi.ShortCore

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable Compression ForwardFeet PlaneCopies Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}
variable {M B₀ B₁ : ℕ} {u₀ v₀ : ℕ → ℕ}

open ContactOrder

namespace Plan

variable (P : Plan d η G)

def rows (P : Plan d η G) (b k h : ℕ) := span b k+k+P.steps h
def bill (P : Plan d η G) (J L h : ℕ) := J+(L+1)^2 * P.cost h

theorem rows_pos (b k h : ℕ) : 0 < P.rows b k h :=
  Nat.add_pos_right _ (P.pos h)

theorem rows_rate (p : Rate .height 0 u₀) (a : Rate .height 0 v₀) :
    Rate .height 0 (fun h => P.rows (u₀ h) (v₀ h) h) :=
  (((p.mul (a.add (.const 2))).add (.const 1)).add a).add P.poly

theorem bill_rate (L : ℕ) (p : Rate .height 1 u₀) :
    Rate .height 1 (fun h => P.bill (u₀ h) L h) :=
  p.add ((Rate.const ((L+1)^2)).mul P.single)

theorem local_test (s : band S) (u : S.n ≤ 2^h) (v : Fintype.card (Time S) ≤ 2^h)
    (w : Check S h L b k J) :
    LocalRings.Geometric (position S) (pairs S) L (P.rows b k h) (P.bill J L h) (16*G) := by
  refine CoreTable.geometric s ((by norm_num : (1:ℝ) ≤ 2).trans P.grow) ?_
  intro Z β _ V T a q
  have size : Sized S Z h := ⟨u,v,enough u v a⟩
  exact ShortCore.count (b:=span b k) (k:=k) P size q le_rfl le_rfl
    (fun _ _ _ l g => apply_check P.grow size l g w)

end Plan

end
end Voronoi.ShortCore
