import Voronoi.TransverseCap.Separated

/-!
# Displacements close to a given direction
-/

namespace Voronoi.OppositeRays

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth TransverseCap
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {W F' G : R3}

structure Approx (U P : R3) (t ε : ℝ) : Prop where
  pos : 0 < t
  near : ‖P-t • U‖ ≤ ε*t

namespace Approx

theorem dot (p : Approx U P t ε) (N : R3) :
    |inner ℝ P N - t*inner ℝ U N| ≤ ε*t*‖N‖ := by
  have v := (abs_real_inner_le_norm (P-t • U) N).trans
    (mul_le_mul_of_nonneg_right p.near (norm_nonneg _))
  rwa [inner_sub_left,real_inner_smul_left] at v

theorem aligned (p : Approx U P t ε) (u : ‖U‖ = 1) :
    t-ε*t ≤ inner ℝ P U := by
  have d := (abs_le.mp (p.dot U)).1
  rw [real_inner_self_eq_norm_sq,u] at d
  linarith only [d]

theorem size (p : Approx U P t ε) (u : ‖U‖ = 1) (tiny : ε ≤ 1) :
    ‖P‖ ≤ 2*t := by
  have d := norm_le_norm_sub_add P (t • U)
  rw [norm_smul,u,Real.norm_of_nonneg p.pos.le] at d
  linarith only [d,p.near,mul_le_mul_of_nonneg_right tiny p.pos.le]

theorem move (p : Approx U P t ε) (l : ‖Q-P‖ ≤ ε*t) : Approx U Q t (2*ε) :=
  ⟨p.pos,by linarith only [l,p.near,norm_sub_le_norm_sub_add_norm_sub Q P (t • U)]⟩

theorem rev (p : Approx U P t ε) : Approx (-U) (-P) t ε := by
  refine ⟨p.pos,?_⟩
  rw [smul_neg,neg_sub_neg,norm_sub_rev]
  exact p.near

theorem add (p : Approx U P t ε) (q : Approx U Q s ε) : Approx U (P+Q) (t+s) ε := by
  refine ⟨add_pos p.pos q.pos,?_⟩
  rw [add_smul,add_sub_add_comm,mul_add]
  exact (norm_add_le _ _).trans (add_le_add p.near q.near)

end Approx

end
end Voronoi.OppositeRays
