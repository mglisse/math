import Voronoi.WideRows.Advance

/-!
# From a single pair to incident pairs
-/

namespace Voronoi.WideRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

def Gain (T : CoreTable.Table S Z n) (E : Finset Z) (w : Finset S.label → ℝ)
    (Y : Z → R3) (A : ℝ) :=
  ∀ e ∈ E, ∀ i j, i < j → ∀ x ∈ T.X j e, w (T.X i e) ≤ A*‖S.Q (T.X j e) x-Y e‖

variable (r : RadialKeys.Series T' V E L w Y G)
include r

theorem upper (pg : 1 ≤ G) (l : e ∈ E) (m : z ∈ E) (eq : V a e = V a z) (i : Fin n)
    (u : l' ∈ T'.X i e) :
    ‖S.Q (T'.X i e) l'-Y z‖ + S.d (T'.X i e) ≤ 203*w (T'.X i e) := by
  have b := mul_le_mul_of_nonneg_right pg (norm_nonneg (Y e-Y z))
  linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q (T'.X i e) l') (Y e) (Y z),b,
    r.close _ _ l _ m eq i,r.high _ (r.outer _ l i).mem,r.near _ l i _ u]

theorem lower (gain : Gain T' E w Y A) (l : e ∈ E) (m : z ∈ E)
    (eq : V a e = V a z) (gap : i.val + 2 ≤ j.val) (u : l' ∈ T'.X j z) :
    G*w (T'.X i e) ≤ A*‖S.Q (T'.X j z) l'-Y z‖ := by
  let k₀ : Fin n := ⟨i.val+1,by omega⟩
  have l₀ : i < k₀ := Nat.lt_succ_self _
  have m₀ : k₀ < j := gap
  exact (r.later _ _ l _ m eq _ _ l₀).trans (gain _ m _ _ m₀ _ u)

theorem positive (gain : Gain T' E w Y A) (pa : 0 < A) (l : e ∈ E)
    (hi : 0 < i.val) (u : l' ∈ T'.X i e) : 0 < ‖S.Q (T'.X i e) l'-Y e‖ := by
  let b₀ : Fin n := ⟨0,by omega⟩
  exact pos_of_mul_pos_right ((r.pos l b₀).trans_le (gain _ l _ _ (show b₀ < i from hi) _ u)) pa.le

end
end Voronoi.WideRows
