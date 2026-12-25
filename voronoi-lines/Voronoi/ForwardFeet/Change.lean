import Voronoi.ForwardFeet.Terms

/-!
# The two radius corrections differ by at most one core chord
-/

namespace Voronoi.ForwardFeet

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

theorem chord (T : Table S Z n) (e : Z) (a : Bool) :
    ‖T.Q e (!a)-T.Q e a‖ = T.D e := by
  unfold Table.D ShiftAngles.chord
  rw [dist_eq_norm]
  cases a
  · exact norm_sub_rev _ _
  rfl

theorem core_dist (T : Table S Z n) (e : Z) (a o : Bool) :
    ‖T.Q e a-T.Q e o‖ ≤ T.D e := by
  by_cases h : a = o
  · rw [h,sub_self,norm_zero]
    exact dist_nonneg
  have t : a = !o := by cases a <;> cases o <;> simp_all
  exact t.symm ▸ (chord T e o).le

variable (q : Valid T V E L K)
include q

theorem gap (m : e ∈ E) (i : Fin n) : |S.r (T.X i e)-S.r (T.C e)| ≤ 1 := by
  obtain ⟨x,y⟩ := q.band _ (q.core _ m).mem
  obtain ⟨u,v⟩ := q.band _ (q.outer _ m i).mem
  exact abs_le.mpr ⟨by linarith only [y,u],by linarith only [x,v]⟩

theorem motions (m : e ∈ E) (i : Fin n) (a : Bool) :
    ‖T.M e i a-T.M e i false‖ ≤ T.D e := by
  cases a
  · rw [sub_self,norm_zero]
    exact (q.chord m).le
  unfold Table.M move
  rw [sub_sub_sub_cancel_left,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (gap q m i)).trans
    ((le_mul_of_one_le_left (norm_nonneg _) (q.band _ (q.core _ m).mem).1).trans_eq
      (NearAxes.contact_gap (q.core _ m)))

theorem feet (m : e ∈ E) (i : Fin n) (a : Bool) :
    ‖T.U e i a‖ ≤ 9*T.t e i false :=
  (offsets (q.core _ m).mem (q.outer _ m i).mem _).1.trans (q.same m i a false)

theorem projection (m : e ∈ E) (i : Fin n) (a : Bool) :
    inner ℝ (T.U e i a) (T.M e i a) = ‖T.U e i a‖^2 := by
  unfold Table.M Table.U Table.Q
  rw [resolve (q.core _ m).mem (q.outer _ m i).mem,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_smul_right,inner_sub_right,
    orth_foot,orth_foot,sub_self,mul_zero,add_zero]

end
end Voronoi.ForwardFeet
