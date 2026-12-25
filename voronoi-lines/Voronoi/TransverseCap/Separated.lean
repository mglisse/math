import Voronoi.TransverseCap.Reverse
import Voronoi.Breadth.Course

/-!
# The forward scale and the actual diameter at pinned contacts
-/

namespace Voronoi.TransverseCap

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}

variable {tag : Keys S n}

/-- Bounds on the change of normal between two observations, in
units of the smaller radius. The normals may come from different lines. -/
structure Change (C J D r R : ℝ) (N O : R3) : Prop where
  rise : J*r ≤ R
  low : D ≤ 4000*r*‖N-O‖
  high : r*‖N-O‖ ≤ 2*C*D

theorem increase (p : Scale C η) (g : Modulus A C) (high : 10^8 ≤ J)
    (m : i ∈ S.M) (mx : x ∈ i) (n : j ∈ S.M) (my : y ∈ j)
    (tr : Turn S i A) (a : Loan S η D i k) (cap : ‖normal S i x-normal S j y‖ ≤ 1)
    (near : ‖S.Q j y-S.Q i x‖ ≤ η*D) (gap : J*S.r i ≤ S.r j) :
    S.d i = D ∧ Change C J D (S.r i) (S.r j) (normal S i x) (normal S j y) := by
  have pi := S.positive_r _ m
  have pd := (S.positive_d _ m).trans_le a.large
  have b : 10^8*S.r i ≤ S.r j := (mul_le_mul_of_nonneg_right high pi.le).trans gap
  have z := lower m mx n my a p.pos p.tiny (p.close pd near) b
  have d := g m mx n my tr cap le_rfl (show S.r i ≤ S.r j by linarith only [pi,b])
  refine ⟨?_,gap,z,?_⟩
  · rcases a.either with h|h
    · exact h
    linarith only [z,d,p.rare pd h near]
  have u := near.trans (mul_le_of_le_one_left pd.le p.cap)
  linarith only [d,mul_le_mul_of_nonneg_left (add_le_add a.large u)
    (zero_le_one.trans p.large)]

theorem separated (p : Scale C η) (g : Modulus A C) (high : 10^8 ≤ J)
    (z : Loans S η (10*C) w tag) (bands : BandGap J S)
    (m : i ∈ S.M) (mx : x ∈ i) (n : j ∈ S.M) (my : y ∈ j)
    (tr : Turn S i A) (cap : ‖normal S i x-normal S j y‖ ≤ 1)
    (key : tag i x = tag j y) (near : ‖S.Q j y-S.Q i x‖ ≤ η*w i)
    (grow : 16384*w i < η*w j) :
    S.d i = w i ∧ Change C J (w i) (S.r i) (S.r j) (normal S i x) (normal S j y) := by
  obtain ⟨_,u⟩ := z.cover _ m
  obtain ⟨_,v⟩ := z.cover _ n
  rcases lt_trichotomy (Guard.band S i) (Guard.band S j) with l|l|l
  · exact increase p g high m mx n my tr u cap near (bands _ m _ n l)
  · exact ((same p g m mx n my tr cap u.large near l).not_ge
      (z.apart _ m _ n l grow _ mx _ my key)).elim
  have d : w i ≤ η*w j := by linarith only [grow,u.large,S.positive_d _ m]
  exact (exclude p g m mx n my tr v cap (u.large.trans d)
    (near.trans ((mul_le_of_le_one_left ((S.positive_d _ m).le.trans u.large) p.cap).trans d))
    ((mul_le_mul_of_nonneg_right high (S.positive_r _ n).le).trans (bands _ n _ m l))).elim

end
end Voronoi.TransverseCap
