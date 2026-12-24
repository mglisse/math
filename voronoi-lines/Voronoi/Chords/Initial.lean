import Voronoi.Chords.Split

/-!
# Reserving an initial step before a graph test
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

structure Room (c δ B A K R : ℝ) : Prop extends Control c B A K R where
  pd : 0 < δ
  capδ : δ ≤ 1
  extra : 1000000 ≤ δ*(c/2)^2*R

namespace Room
variable (p : Room c δ B A K R)
include p

theorem pr : 0 < R :=
  pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by norm_num) p.pa) p.wide)
    (pow_pos p.pc 10).le

theorem moving : 20100 < c^2/10000*R := by linarith only [p.spare.1]

theorem δgap : 4020 ≤ δ*R := by
  have b : (c/2)^2 ≤ 1 := pow_le_one₀ (half_pos p.pc).le (by linarith only [p.cap])
  linarith only [p.extra,mul_le_mul_of_nonneg_right b (mul_pos p.pd p.pr).le]

theorem cg : 2010000 ≤ c*R := by
  have s : c^2 ≤ c := by simpa [sq] using mul_le_of_le_one_left p.pc.le p.cap
  linarith only [p.spare.1,mul_le_mul_of_nonneg_right s p.pr.le]

theorem bg : 20*B*402 ≤ c*R := by
  have s := mul_le_of_le_one_left p.pa.le p.cap
  have b := pow_le_of_le_one p.pc.le p.cap (by decide : (3:ℕ) ≠ 0)
  linarith only [p.big,p.jr.1,s,p.pb,mul_le_mul_of_nonneg_right b p.pr.le]

theorem full : 1000000000000000*402 ≤ c^3*R := by
  linarith only [p.wide,p.ample,mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one p.pc.le p.cap (by decide : 3 ≤ 10)) p.pr.le]

end Room

structure BasePoint (S : Sample R3 χ) (c δ B : ℝ) (x y : S.label) (d : ℝ) : Prop where
  left : ‖(S.L x).p‖ ≤ d
  right : ‖(S.L y).p‖ ≤ d
  adjust : ‖(S.L x).p‖ ≤ δ/20*d
  small : ‖(S.L x).p‖ ≤ c/10000*d
  off : ‖(S.L y).p‖ ≤ c/10000*d
  tiny : 1000000000000000*width S x y ≤ c^3*d
  trim : 20*B*width S x y ≤ c*d
  ratio : 804*width S x y ≤ δ*(c/2)^2*d

theorem Room.basePoint (p : Room c δ B A K R) (e : S.Hit i x y)
    (a : ∀ z, z = x ∨ z = y → ‖S.Q i z‖ ≤ 201*S.d i)
    (g : R*S.d i ≤ d) : BasePoint S c δ B x y d := by
  have l := ((S.L x).sizes _).1.trans (a x (.inl rfl))
  have r := ((S.L y).sizes _).1.trans (a y (.inr rfl))
  have v : width S x y ≤ 402*S.d i := by
    unfold width spanVec
    linarith only [norm_sub_le (S.L x).p (S.L y).p,l,r]
  have z := (S.positive_d i e.mem).le
  have m : 201*S.d i ≤ c/10000*d := by
    linarith only [mul_le_mul_of_nonneg_right p.cg z,mul_le_mul_of_nonneg_left g p.pc.le]
  have b : 201*S.d i ≤ d := by
    linarith only [m,z,mul_le_mul_of_nonneg_right p.cap
      ((mul_nonneg p.pr.le z).trans g)]
  refine ⟨l.trans b,r.trans b,?_,l.trans m,r.trans m,?_,?_,?_⟩
  · linarith only [l,mul_le_mul_of_nonneg_right p.δgap z,
      mul_le_mul_of_nonneg_left g p.pd.le]
  · linarith only [v,mul_le_mul_of_nonneg_right p.full z,
      mul_le_mul_of_nonneg_left g (pow_pos p.pc 3).le]
  · linarith only [mul_le_mul_of_nonneg_left v p.pb.le,mul_le_mul_of_nonneg_right p.bg z,
      mul_le_mul_of_nonneg_left g p.pc.le]
  linarith only [v,z,mul_le_mul_of_nonneg_right p.extra z,
    mul_le_mul_of_nonneg_left g (mul_pos p.pd (pow_pos (half_pos p.pc) 2)).le]

end
end Voronoi.Chords
