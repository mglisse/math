import Voronoi.Ribbon.Seen

/-!
# Changing the origin of the angular measurement
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

private theorem tiny (a : 0 < h) (s : 0 < δ) (k : δ ≤ 1)
    (step : 1000000*h ≤ δ*d) (lower : d^2 ≤ h*B)
    (bound : A^2 ≤ h^2+200004*h*B) :
    4*A ≤ δ*B := by
  have bp := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans lower) a
  have z : 1000000000000*h ≤ δ^2*B := by
    apply le_of_mul_le_mul_left _ a
    linarith only [pow_le_pow_left₀ (by positivity) step 2,
      mul_le_mul_of_nonneg_left lower (sq_nonneg δ)]
  have l : h ≤ B := by
    linarith only [z,a,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.le k 2) bp]
  by_contra! deny
  linarith only [bound,mul_le_mul_of_nonneg_left l a.le,mul_le_mul_of_nonneg_right z bp,
    pow_lt_pow_left₀ deny (mul_nonneg s.le bp) (by decide : (2:ℕ) ≠ 0),mul_nonneg a.le bp]

theorem Patch.seen (w₀ : Patch S c M θ h) (p : Pose S i) (t : Pose S j)
    (e : S.Hit i x y) (a : S.Hit j x y) (s : 0 < δ) (k : δ ≤ 1)
    (small : ∃ v ∈ i, ‖S.Q i v‖ ≤ S.d i/100) (step : 1000000*h ≤ δ*S.d i)
    (near : ∃ z ∈ j, ‖S.Q j z‖ ≤ S.d i) (ord : jump M*‖S.X i‖ ≤ ‖S.X j‖)
    (cap : ‖view S j-N‖ ≤ δ/2) (ref : 2*h*‖view S i-N‖ ≤ M*mass S i) :
    Observed S δ N j x y ∧ mass S i ≤ 2*h*‖view S j-N‖ := by
  obtain ⟨z,hz,b⟩ := near
  obtain ⟨v,hv,z₀⟩ := small
  have g₁ := w₀.lower p t hv hz z₀ b ord
  have g := le_trans (le_mul_of_one_le_left p.ma.le w₀.big) g₁
  have len : ‖S.X i‖ ≤ ‖S.X j‖ := by
    linarith only [ord,p.length,mul_le_mul_of_nonneg_right (jump_large w₀.big) p.length.le]
  have r : ‖view S i-view S j‖ ≤ 2*‖view S j-N‖ := by
    apply le_of_mul_le_mul_left _ w₀.ph
    have z := norm_sub_le_norm_sub_add_norm_sub (view S i) N (view S j)
    rw [norm_sub_rev N] at z
    linarith only [mul_le_mul_of_nonneg_left z w₀.ph.le,ref,g₁]
  have b₀ : mass S i ≤ 2*h*‖view S j-N‖ := by
    linarith only [g,mul_le_mul_of_nonneg_left r w₀.ph.le]
  refine ⟨⟨t,a,cap,pos_of_mul_pos_right (p.ma.trans_le b₀) (by have := w₀.ph; positivity),?_⟩,b₀⟩
  intro l hl
  have o := w₀.off _ t.mem l (a.mem_of hl)
  have f : ‖S.Q j l‖^2 = ‖(S.L l).p‖^2 + ((S.L l).station (S.X j))^2 :=
    (S.L l).station_norm _
  have bill := w₀.cost p t (e.mem_of hl) hz b len
  have z₀ : ((S.L l).station (S.X j))^2 = (‖S.X j‖*aim S j l)^2 := by rw [t.station,sq_abs]
  have l₀ : S.d i ^ 2 ≤ h*(‖S.X j‖*‖view S i-view S j‖) := by
    rw [← p.moment]
    linarith only [mul_le_mul_of_nonneg_left g t.length.le,mul_le_mul_of_nonneg_right len p.ma.le]
  have b₁ : ‖S.Q j l‖^2 ≤ h^2+200004*h*(‖S.X j‖*‖view S i-view S j‖) := by
    linarith only [f,z₀,pow_le_pow_left₀ (norm_nonneg _) o 2,
      mul_le_mul_of_nonneg_left bill t.length.le,mul_le_mul_of_nonneg_left g t.length.le]
  linarith only [tiny w₀.ph s k step l₀ b₁,mul_le_mul_of_nonneg_left r (mul_pos s t.length).le]

end
end Voronoi.Ribbon

