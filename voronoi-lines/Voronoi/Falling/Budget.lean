import Voronoi.Falling.Kept

/-!
# How much a borrower can report
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

namespace Groups
variable (b : Groups S c ε η J δ a t h g)
include b

theorem enlarged (mi : i ∈ S.M) (mk : k ∈ S.M) (e : g i < g k) :
    100000000*enlargement η*S.d i ≤ δ*S.d k := by
  have f : enlargement η ≤ (enlargement η)^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans (large b.setup)) (large b.setup)
  have d := S.positive_d _ mi
  have t := mul_le_mul f (show S.d i ≤ t i by linarith only [b.toRows.strong mi,d])
    d.le (sq_nonneg _)
  linarith only [b.second mi mk e,t,mul_pos (zero_lt_one.trans_le (large b.setup)) d]

theorem square (mi : i ∈ S.M) (mk : k ∈ S.M) (e : g i < g k) :
    10000000000*(enlargement η*S.d i)^2 ≤ S.d k*(2*h i) := by
  have r := b.second mi mk e
  have l := (b.low.trans b.setup.hc)
  have z := r.trans (mul_le_of_le_one_left (S.positive_d _ mk).le l)
  have u := mul_le_mul z (b.width _ mi).2 (mul_pos (b.pa _ mi) (S.positive_d _ mi)).le
    (S.positive_d _ mk).le
  rw [mul_pow,b.toRows.identity mi,← mul_assoc,← mul_assoc]
  exact u

/-- The diameter used in the test can come from any earlier group.
If its row is later than that of i, its width band can only be smaller. -/
theorem budget (mi : i ∈ S.M) (mj : j ∈ S.M) (mk : k ∈ S.M)
    (e : g i < g k) (v : g j < g k) :
    2*(enlargement η*S.d j)^2 ≤ h i*(S.d k/1000) := by
  have d := S.positive_d _ mk
  have p := mul_pos (b.pos _ mi) d
  by_cases r : 2*S.d i ≤ S.d j
  · linarith only [b.square mj mk v,p,mul_le_mul_of_nonneg_left (b.order _ mi _ mj r) d.le]
  have z := zero_lt_one.trans_le (large b.setup)
  have l := mul_le_mul_of_nonneg_left (not_le.mp r).le z.le
  have a := mul_pos z (S.positive_d _ mj)
  linarith only [b.square mi mk e,p,pow_le_pow_left₀ a.le l 2]

theorem much_smaller (mj : j ∈ S.M) (v : S.d i ≤ S.d j) :
    S.d i ≤ η/100000*(enlargement η*S.d j) := by
  have e := b.setup.ph
  rw [← mul_assoc,enlargement]
  have d : η/100000*(1000000/η) = 10 := by field_simp; norm_num
  rw [d]
  linarith only [v,S.positive_d _ mj]

end Groups

end
end Voronoi.Falling
