import Voronoi.BoxKeys.Compare

/-!
# Counting a group of shifts with positive projection
-/

namespace Voronoi.BoxKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys KeyNet Tier GraphCopies PlaneCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

variable (d₀ : Boxes S D p) (k₀ : 1000000 ≤ K) (u₀ : ‖U‖ ≤ 1) (w : Gaps S.M p T V E L K)
    (ok : ∀ e ∈ E, ∀ i, Reads U (shift (S:=S) p T e i))
include d₀ k₀ u₀ w ok

theorem steps [Fintype Z] (size : Size Z h) (paths : LinearSlice.Paths m)
    (many : SlabWalk.required d m h ≤ n) :
    ThinAt V E ((L+1)^2 * PlaneCopies.price d m h) := by
  rcases E.eq_empty_or_nonempty with e|⟨x,l⟩
  · subst E
    exact Nat.zero_le _
  let a : Fin n := ⟨0,(SlabWalk.required_pos _ _ _).trans_le many⟩
  have pos := (ok _ l a).positive (by rw [shift_norm]; exact w.pos _ l _)
  obtain ⟨t,gap⟩ := SlabWalk.layers (b:=PlaneCopies.count d m h) (k:=distance h) many
  refine slabs ((seen w.toMarked).pick t) (Frame.dir_unit pos) paths le_rfl size ?_
  intro x y g i j lt b c
  rw [Frame.direction,real_inner_smul_right,real_inner_smul_right]
  exact mul_lt_mul_of_pos_left (walk d₀ k₀ u₀ w ok (i:=t i) (j:=t j) g (gap lt) b c)
    (inv_pos.mpr pos)

end
end Voronoi.BoxKeys
