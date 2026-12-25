import Voronoi.ShortCore.Local

/-!
# The remaining test and the marked count for a single band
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

structure Task (d L : ℕ) where
  steps : ℕ → ℕ
  depth : ℕ → ℕ
  fee : ℕ → ℕ
  length : Rate .height 0 steps
  scales : Rate .height 0 depth
  single : Rate .height 1 fee
  test : ∀ h (S : Sample R3 (some d)), Check S h L (steps h) (depth h) (fee h)

def Test (d : ℕ) := ∀ L, Nonempty (Task d L)

theorem Task.count {D m : ℕ} (P : Plan d η G)
    (u : Spatial.Packing (Data × ℝ) (8*3+2) D)
    (v : Spatial.Packing (Data × ℝ) (8*(3*(16*G))+2) m)
    (a : Task d (D*2)) :
    ∃ C : ℕ, ∀ h (S : Sample R3 (some d)), S.n ≤ 2^h → Fintype.card (Time S) ≤ 2^h →
      band S → S.M.card ≤ (support S.M).card * 2^((logStar h+2)^C) := by
  obtain ⟨C,c⟩ := LocalRings.per_pair (.const D) (.const m)
    (P.rows_rate a.length a.scales) (P.bill_rate (D*2) a.single)
  refine ⟨C,?_⟩
  intro h S size card r
  exact c h (by norm_num) u (by linarith only [P.grow]) v (ContactOrder.unique S r)
    (comparable r) (P.rows_pos _ _ h) (P.local_test r size card (a.test h S))
    size card (supported S) (ContactOrder.small S) S.small S.M (fun _ x => full x)

end
end Voronoi.ShortCore
