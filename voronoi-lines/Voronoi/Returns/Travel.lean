import Voronoi.Returns.Cut

/-!
# Travel forced by a pair crossing the partition
-/

namespace Voronoi.Returns

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset S.label} {a t : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

namespace Cut

variable (b : Cut S a j z I) (p : Measurements S a t)
include p b

/-- An earlier occurrence of a crossing pair must either have
substantial transverse spread or be far away along *both* lines. -/
theorem step (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i)
    (l : x ∈ I) (r : y ∈ j \ I) :
    a j*S.d j ≤ 3*a i*(S.d i + 6*‖S.Q j z-S.Q i x‖) := by
  linarith only [b.split _ l _ r,shift p mi mx my (S.Q j z)]

theorem cost (mi : i ∈ S.M) (mj : j ∈ S.M) (mx : x ∈ i) (my : y ∈ i)
    (l : x ∈ I) (r : y ∈ j \ I) (pair : u = x ∨ u = y) :
    a j*S.d j ≤ a i*(21*S.d i + 18*S.d j + 18*‖S.Q j u-S.Q i u‖) := by
  obtain ⟨hit,old⟩ : u ∈ j ∧ u ∈ i := by
    rcases pair with rfl|rfl
    · exact ⟨b.sub l,mx⟩
    exact ⟨(mem_sdiff.mp r).1,my⟩
  have v := Aspect.span mj hit (b.sub b.mem)
  have w := Aspect.span mi mx old
  have k : 3*(S.d i + 6*‖S.Q j z-S.Q i x‖) ≤
      21*S.d i + 18*S.d j + 18*‖S.Q j u-S.Q i u‖ := by
    linarith only [v,w,norm_sub_le_norm_sub_add_norm_sub (S.Q j z) (S.Q j u) (S.Q i u),
      norm_sub_le_norm_sub_add_norm_sub (S.Q j z) (S.Q i u) (S.Q i x)]
  refine (b.step p mi mx my l r).trans ?_
  rw [mul_comm (3:ℝ) (a i),mul_assoc]
  exact mul_le_mul_of_nonneg_left k (p.pa _ mi).le

theorem far (mi : i ∈ S.M) (mj : j ∈ S.M) (mx : x ∈ i) (my : y ∈ i)
    (l : x ∈ I) (r : y ∈ j \ I) (pair : u = x ∨ u = y)
    (d : S.d i ≤ S.d j) (large : 1 ≤ B) (h : 60*B*a i ≤ a j) :
    B*S.d j < ‖S.Q j u-S.Q i u‖ := by
  have v := S.positive_d _ mj
  have w := p.pa _ mi
  have g : S.d j ≤ B*S.d j := le_mul_of_one_le_left v.le large
  by_contra! deny
  have q : 21*S.d i + 18*S.d j + 18*‖S.Q j u-S.Q i u‖ < 60*B*S.d j := by
    linarith only [v,g,d,deny]
  linarith only [mul_lt_mul_of_pos_left q w,mul_le_mul_of_nonneg_right h v.le,
    b.cost p mi mj mx my l r pair]


/-- Across this cut a nearby repetition forces strong growth of
pressure with diameter. No condition on the radii is needed. -/
theorem grow (mi : i ∈ S.M) (mj : j ∈ S.M) (mx : x ∈ i) (my : y ∈ i)
    (l : x ∈ I) (r : y ∈ j \ I) (pair : u = x ∨ u = y)
    (d : S.d i ≤ S.d j) (large : 1 ≤ B) (s : ‖S.Q j u-S.Q i u‖ ≤ B*S.d j) :
    t i*S.d j < 60*B*t j*S.d i := by
  have v := lt_of_not_ge fun h => (b.far p mi mj mx my l r pair d large h).not_ge s
  rw [p.size _ mi,p.size _ mj]
  linarith only [mul_lt_mul_of_pos_left v (mul_pos (p.pt _ mi) (p.pt _ mj))]

end Cut

end
end Voronoi.Returns
