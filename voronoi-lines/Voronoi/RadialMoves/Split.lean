import Voronoi.RadialMoves.Data

/-!
# A common positive projection or almost opposite directions
-/

namespace Voronoi.RadialMoves

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays RaySteps Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}
variable {C δ : ℝ} {Y : Z → R3} {W₀ : R3}

structure Pair (T : Table S Z n) (E : Finset Z) (Y : Z → R3) (ε : ℝ)
    (B : Bool → R3) : Prop where
  unit : ∀ a, ‖B a‖ = 1
  near : ∀ e ∈ E, ∀ i o, ‖dir T Y i e o-B o‖ ≤ ε/16

variable {B' : Bool → R3}

theorem split (x : ∀ a, ‖B' a‖ = 1) (p : 0 < ε) :
    (∃ U : R3, ‖U‖ = 1 ∧ ∀ a, ε/4 ≤ inner ℝ (B' a) U) ∨
      ∀ a, ‖B' a-side (B' false) a‖ ≤ ε/2 := by
  let V := B' false+B' true
  rcases le_total (ε/2) ‖V‖ with q|q
  · have d : 0 < ‖V‖ := (half_pos p).trans_le q
    refine .inl ⟨_,Frame.dir_unit d,fun a => ?_⟩
    have eq : ‖V‖^2 = 2*inner ℝ (B' a) V := by
      unfold V
      cases a <;> rw [norm_add_sq_real,inner_add_right] <;>
        simp only [real_inner_self_eq_norm_sq,x,real_inner_comm (B' false) (B' true)] <;> ring
    apply le_of_mul_le_mul_left _ d
    rw [← real_inner_smul_right,← Frame.dir_eq d]
    linarith only [eq,mul_le_mul_of_nonneg_right q d.le]
  right
  intro a
  cases a
  · simp [side,(half_pos p).le]
  simpa only [side,if_true,sub_neg_eq_add,add_comm,V] using q

theorem Pair.pos (r : Pair T E Y ε B') (u : ‖U‖ = 1) (q : ∀ a, ε/4 ≤ inner ℝ (B' a) U)
    (m : e ∈ E) (i) (a) : 3*(ε/16) ≤ inner ℝ (dir T Y i e a) U := by
  have t := real_inner_le_norm (B' a-dir T Y i e a) U
  rw [inner_sub_left,u,mul_one,norm_sub_rev] at t
  linarith only [t,r.near e m i a,q a]

end
end Voronoi.RadialMoves
