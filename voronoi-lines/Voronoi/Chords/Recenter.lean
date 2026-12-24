import Voronoi.Chords.Ratios

/-!
# Recentering a group of similar offsets
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

theorem moved_d (S : Sample R3 χ) (O : R3) (i : Finset S.label) :
    (S.inUnits O one_pos).d i = S.d i := div_one _

theorem moved_p (S : Sample R3 χ) (O : R3) (x : S.label) :
    ‖((S.inUnits O one_pos).L x).p‖ ≤ ‖(S.L x).p-O‖ := by
  have a := (((S.L x).inUnits O 1).sizes (Site.moved O 1 (S.L x).p)).1
  rw [Site.inUnits_foot,Site.moved,inv_one,one_smul,Site.foot,Site.atStation,Site.station,
    Site.direction_orth,zero_smul,add_zero] at a
  exact a

theorem moved_error (S : Sample R3 χ) (O : R3) (x : S.label) :
    ‖((S.inUnits O one_pos).L x).p-((S.L x).p-O)‖ = |inner ℝ (S.L x).u O| := by
  change ‖(1:ℝ)⁻¹ • ((S.L x).foot O-O)-_‖ = _
  rw [inv_one,one_smul,sub_sub_sub_cancel_right,Site.foot,Site.atStation,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,(S.L x).unit,mul_one]
  rfl

theorem along_error (S : Sample R3 χ) (O : R3) (x : S.label) :
    |inner ℝ (S.L x).u O| ≤ ‖(S.L x).p-O‖ := by
  have a := abs_real_inner_le_norm (S.L x).u ((S.L x).p-O)
  rw [inner_sub_right,Site.direction_orth,zero_sub,abs_neg,(S.L x).unit,one_mul] at a
  exact a

theorem other_error (S : Sample R3 χ) (O : R3) (x y : S.label) :
    |inner ℝ (S.L y).u O| ≤ ‖(S.L x).p-O‖ + slope S x y * ‖O‖ := by
  have a := abs_real_inner_le_norm ((S.L y).u-(S.L x).u) O
  rw [inner_sub_left] at a
  have b := abs_add_le (inner ℝ (S.L y).u O-inner ℝ (S.L x).u O) (inner ℝ (S.L x).u O)
  rw [sub_add_cancel,add_comm] at b
  exact b.trans (add_le_add (along_error _ _ _) a)

theorem direction_move (a : Pose S i) (b : Pose (S.inUnits O one_pos) i) :
    ‖S.X i‖ * ‖view S i-view (S.inUnits O one_pos) i‖ ≤ 2*‖O‖ := by
  let T := S.inUnits O one_pos
  have eq : S.X i-T.X i = O := by
    change S.X i-Site.moved O 1 (S.X i) = O
    rw [Site.moved,inv_one,one_smul,sub_sub_cancel]
  have z := norm_sub_norm_le (S.X i) (T.X i)
  have w := norm_sub_norm_le (T.X i) (S.X i)
  rw [eq] at z
  rw [norm_sub_rev,eq] at w
  have e : ‖‖T.X i‖-‖S.X i‖‖ ≤ ‖O‖ := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [z],w⟩
  have g : ‖T.X i-‖S.X i‖ • view T i‖ ≤ ‖O‖ := by
    have r : T.X i = ‖T.X i‖ • view T i := b.rep
    conv_lhs => arg 1; lhs; rw [r]
    rw [← sub_smul,norm_smul,b.unit,mul_one]
    exact e
  have w₀ := norm_sub_le_norm_sub_add_norm_sub (S.X i) (T.X i) (‖S.X i‖ • view T i)
  rw [eq] at w₀
  rw [← Real.norm_of_nonneg (norm_nonneg (S.X i)),← norm_smul,smul_sub,← a.rep]
  exact w₀.trans (by linarith only [g])

end
end Voronoi.Chords
