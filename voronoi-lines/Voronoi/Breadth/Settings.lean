import Voronoi.Breadth.Loans
import Voronoi.Breadth.Direction

/-!
# Uniform constants for the scale comparison
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}

structure Setup (c ε η J : ℝ) : Prop where
  pos : 0 < c
  tiny : 1000*c ≤ 1
  pe : 0 < ε
  small : 1000000*ε ≤ c*c*c
  ph : 0 < η
  mesh : 100*η ≤ ε
  band : 100 ≤ c*c*J

namespace Setup

theorem make (pc : 0 < c) (tiny : 1000*c ≤ 1) : ∃ ε η J, Setup c ε η J := by
  let e := c*c*c/1000000
  refine ⟨e,e/100,100/(c*c),pc,tiny,by unfold e; positivity,by unfold e; linarith,
    by unfold e; positivity,by linarith,?_⟩
  rw [mul_div_cancel₀ _ (by positivity : c*c ≠ 0)]

variable (p : Setup c ε η J)
include p

theorem cap : c ≤ 1 := by linarith only [p.tiny,p.pos]
theorem cube : c*c*c ≤ c*c := by
  simpa only [mul_one] using mul_le_mul_of_nonneg_left p.cap (mul_pos p.pos p.pos).le
theorem sq : c*c ≤ c := by
  simpa only [mul_one] using mul_le_mul_of_nonneg_left p.cap p.pos.le
theorem eps : ε ≤ c*c := by linarith only [p.small,p.pe,p.cube]
theorem ec : ε ≤ c := p.eps.trans p.sq
theorem eh : η ≤ ε := by linarith only [p.ph,p.mesh]
theorem hc : η ≤ 1 := p.eh.trans (p.ec.trans p.cap)
theorem jp : 0 < J :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ) < 100) p.band)
    (mul_pos p.pos p.pos).le
theorem high : 100 ≤ J := by
  linarith only [p.band,mul_le_mul_of_nonneg_right (p.sq.trans p.cap) p.jp.le]

end Setup

def Force (c D r R : ℝ) (N O V : R3) :=
  c*(D/r) ≤ inner ℝ V (N-O) + c*‖N-O‖ + D/(c*R)

end
end Voronoi.Breadth
