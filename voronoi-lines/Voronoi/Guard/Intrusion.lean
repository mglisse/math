import Voronoi.Guard.Scene

/-!
# A smaller transverse patch controls the direction of every possible intruder
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j a s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}

variable (p : Tuning P A H B K c M γ ρ)
include p

theorem reach_small : ρ ≤ 1/100 := by
  have t := mul_pos (mul_pos (by norm_num : (0:ℝ) < 201) (show 0 < 4*K by
    linarith only [p.gap])) (reach_pos (by linarith only [p.gap] : 0 < 8*(4*K)) p.pa)
  linarith only [mul_pos t p.pos,p.close,p.tiny]

/-- Comparison with an incoming ball j uses only its one contact y. -/
theorem intrusion (w : Patch A H S) (a : Pair S (4*K) ρ i s) (hj : j ∈ S.M) (hy : y ∈ j)
    (tiny : ‖S.Q j y‖ ≤ 2*ρ*S.d s) (high : 8*S.r s < S.r j) :
    ‖view S s-view S j‖ ≤ c/2*aperture S s := by
  let J := 4*K
  let R := 201*J*ρ*aperture S s
  have big : 1 ≤ J := by unfold J; linarith only [p.gap]
  have pos := zero_lt_one.trans_le big
  have lo : 10*‖S.Q j y‖ ≤ S.r j := by
    linarith only [tiny,mul_le_mul_of_nonneg_right p.low a.right.pd.le,
      high,w.slim a.right.mem,a.right.pd]
  obtain ⟨len,_,z⟩ := view_normal hj hy lo
  have ord : ‖S.X s‖ ≤ ‖S.X j‖ := by
    linarith only [(abs_le.mp z).1,lo,w.length a.right |>.1,high,S.positive_r _ a.right.mem]
  have d : 201*(ρ*S.d s) ≤ R*‖S.X i‖ := by
    have q : S.d s ≤ J*‖S.X i‖*aperture S s := a.right.spread.symm.le.trans
      (mul_le_mul_of_nonneg_right a.second a.right.ap.le)
    unfold R
    linarith only [mul_le_mul_of_nonneg_left q p.pos.le]
  have e : 201*(ρ*S.d s) ≤ R*‖S.X j‖ := by
    have q : S.d s ≤ J*‖S.X j‖*aperture S s := a.right.spread.symm.le.trans
      (mul_le_mul_of_nonneg_right (ord.trans (le_mul_of_one_le_left len.le big)) a.right.ap.le)
    unfold R
    linarith only [mul_le_mul_of_nonneg_left q p.pos.le]
  have sight : Sight S i j y (8*J) R := by
    refine ⟨a.left,hj,len,hy,w.close a.left hj hy lo,?_,?_,?_,?_⟩
    · have h : ‖S.X i‖ ≤ J*‖S.X s‖ := a.first
      linarith only [h,mul_le_mul_of_nonneg_left ord pos.le,mul_pos pos len]
    · exact ((S.L y).sizes (S.X j)).1.trans (tiny.trans (by
        linarith only [d,mul_pos p.pos a.right.pd]))
    · linarith only [tiny,e,mul_pos p.pos a.right.pd]
    linarith only [d,a.near]
  have v := sight.angle (w.turn _ a.left.mem) (by positivity) p.pa
  have f : (1+201*J*reach (8*J) A)*ρ ≤ c/2 := p.close
  have h := a.cone
  rw [norm_sub_rev] at h
  unfold R at v
  linarith only [mul_le_mul_of_nonneg_right f a.right.ap.le,h,v,
    norm_sub_le_norm_sub_add_norm_sub (view S s) (view S i) (view S j)]

end
end Voronoi.Guard
