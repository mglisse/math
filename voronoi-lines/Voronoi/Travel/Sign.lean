import Voronoi.Travel.Advance

/-!
# Predicting the sign on the earlier sphere
-/

namespace Voronoi.Travel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}

def orient (b : Bool) (x : ℝ) : ℝ := if b then x else -x

structure Direction (S : Sample R3 χ) (i : Finset S.label) (x : S.label) (b : Bool) : Prop where
  choice : ∃ y, Arm S i x y ∧
    orient b (inner ℝ (S.L y).u (S.Q i y-S.Q i x)) ≤ 0

theorem predict (mi : i ∈ S.M) (x : S.label) : ∃ b, Direction S i x b := by
  obtain ⟨y,h⟩ := arm mi x
  rcases le_total (inner ℝ (S.L y).u (S.Q i y-S.Q i x)) 0 with l|l
  · exact ⟨true,_,h,l⟩
  exact ⟨false,_,h,neg_nonpos.mpr l⟩

theorem tangent (mi : i ∈ S.M) (x y : S.label) :
    S.r i*inner ℝ (S.L y).u (normal S i x) =
      inner ℝ (S.L y).u (S.Q i y-S.Q i x) := by
  have a := congrArg (inner ℝ (S.L y).u) (residual mi y)
  dsimp only at a
  rw [real_inner_smul_right,normal_orth,inner_sub_right] at a
  rw [← real_inner_smul_right,residual mi,inner_sub_right,inner_sub_right]
  linarith only [a]

private theorem calc_sign (p : 0 < d) (pr : 0 < r)
    (l : 1000000*d ≤ |s|) (w : d ≤ 3*|A|) (z : s*B < 0)
    (c : 1000*|A-r*B| ≤ 8*d)
    (b : Bool) (f : orient b A ≤ 0) : 1000000*d ≤ orient b s := by
  obtain ⟨u,v⟩ := abs_le.mp (show |A-r*B| ≤ 8*d/1000 by linarith only [c])
  cases b
  · change -A ≤ 0 at f
    rw [abs_of_nonneg (by linarith only [f] : 0 ≤ A)] at w
    have t : 0 < B := pos_of_mul_pos_right (by linarith only [p,w,v] : 0 < r*B) pr.le
    have y : s < 0 := neg_of_mul_neg_left z t.le
    rw [abs_of_neg y] at l
    exact l
  change A ≤ 0 at f
  rw [abs_of_nonpos f] at w
  have t : B < 0 := neg_of_mul_neg_right (by linarith only [p,w,u] : r*B < 0) pr.le
  have y : 0 < s := by
    by_contra! h
    exact (not_le_of_gt z) (mul_nonneg_of_nonpos_of_nonpos h t.le)
  rw [abs_of_pos y] at l
  exact l

variable {b : Bool}

theorem Visit.sign (p : Thin S T) (g : Visit S T i j x) (h : Direction S i x b) :
    1000000*S.d i ≤ orient b (step S i j x) := by
  obtain ⟨y,l,f⟩ := h.choice
  refine calc_sign (S.positive_d _ g.first) (S.positive_r _ g.first) (g.far_shift p l)
    (p.station g.first g.a l.mem l.big) (g.away p l) ?_ b f
  rw [← tangent g.first,← mul_sub,abs_mul,abs_of_pos (S.positive_r _ g.first),← mul_assoc]
  exact p.parallel g.first g.a l.mem g.close

def Test (S : Sample R3 χ) (V : R3) :=
  ‖V‖ ≤ 2 ∧ ∀ i ∈ S.M, ∀ x ∈ i, 1 ≤ 2*inner ℝ V (S.L x).u

def read (V : R3) (b : Bool) (Q : R3) := orient b (inner ℝ V Q)

theorem Visit.progress (p : Thin S T) (g : Visit S T i j x) (h : Direction S i x b)
    (w : Test S V) :
    read V b (S.Q i x) + 500000*S.d i ≤ read V b (S.Q j x) := by
  have a := g.sign p h
  have l := S.positive_d _ g.first
  have m := mul_le_mul_of_nonneg_left (w.2 _ g.first _ g.a)
    (show 0 ≤ orient b (step S i j x) by linarith only [a,l])
  have e := congrArg (inner ℝ V) (travel S i j x)
  dsimp only at e
  rw [inner_sub_right,real_inner_smul_right] at e
  cases b <;> simp only [read,orient,Bool.false_eq_true,if_false,if_true] at m a ⊢ <;>
    linarith only [a,m,e]

theorem read_near (h : ‖X-Y‖ ≤ D) (w : Test S V) (b : Bool) :
    read V b X ≤ read V b Y+2*D := by
  have e := abs_le.mp ((abs_real_inner_le_norm V (X-Y)).trans
    (mul_le_mul w.1 h (norm_nonneg _) (by norm_num)))
  rw [inner_sub_right] at e
  cases b <;> simp only [read,orient,Bool.false_eq_true,if_false,if_true] <;> linarith only [e.1,e.2]

theorem read_flip (V : R3) (b : Bool) (Q : R3) :
    read V (!b) Q = -read V b Q := by cases b <;> simp [read,orient]

end
end Voronoi.Travel
