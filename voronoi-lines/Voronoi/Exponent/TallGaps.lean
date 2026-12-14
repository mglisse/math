import Voronoi.Exponent.TallBand

/-!
# A high block and the intervals below it
-/

namespace Voronoi.Exponent

open Height Finset Nearest Tall

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N : E} {K H M R ξ L U : ℝ} {q : ℕ}

namespace Nearest.TestGraph

variable (G : TestGraph S q)

theorem site_label (x : G.I ⊕ G.J) :
    Sum.elim G.A G.B x = S.L (G.label x) := by cases x <;> rfl

theorem proper {S : Sample E} (G : TestGraph S q) (X : E) : Tall.Proper G.A G.B X := by
  constructor
  · intro a b n
    rw [G.site_label,G.site_label]
    exact S.skew.feet (G.label_inj.ne n) X
  · intro a b n
    rw [G.site_label,G.site_label]
    exact S.skew.angle _ _ (G.label_inj.ne n)

theorem last (b : Band S N K) (ph : 0 < H)
    (win : ∀ e, ∃ i, S.Hit i (G.x e) (G.y e) ∧ H ≤ S.Z N i) :
    Tall.Last N (Sum.elim G.A G.B) H K := by
  have used (x : G.I ⊕ G.J) : ∃ i ∈ S.M, G.label x ∈ i ∧ H ≤ S.Z N i := by
    rcases x with l|m
    · obtain ⟨e,rfl⟩ := G.usedL l
      obtain ⟨i,h,ht⟩ := win e
      exact ⟨i,h.mem,h.left,ht⟩
    · obtain ⟨e,rfl⟩ := G.usedR m
      obtain ⟨i,h,ht⟩ := win e
      exact ⟨i,h.mem,h.right,ht⟩
  intro x
  obtain ⟨i,hi,hx,ht⟩ := used x
  rw [G.site_label]
  refine ⟨S.X i,b.lower_high hi hx ph ht,?_⟩
  intro y
  rw [G.site_label]
  exact (S.s.mark _ hi).wins.win hx (G.label y)

end Nearest.TestGraph

namespace Tall

structure Ratios (K ξ M R : ℝ) : Prop where
  pos : 0 < ξ
  expand : 2 ≤ M
  first : 1+3*K ≤ ξ*(M-1)
  advance : 200*K^2 ≤ R
  last : 5*K^2 ≤ ξ*R

theorem ratios (K : ℝ) (px : 0 < ξ) : ∃ M R, Ratios K ξ M R := by
  let M := max 2 (1+(1+3*K)/ξ)
  let R := max (200*K^2) (5*K^2/ξ)
  refine ⟨M,R,px,le_max_left _ _,(div_le_iff₀' px).mp ?_,le_max_left _ _,
    (div_le_iff₀' px).mp (le_max_right _ _)⟩
  exact le_sub_iff_add_le'.mpr (le_max_right _ _)

namespace Ratios

variable (a : Ratios K ξ M R)
include a

theorem large (big : 1 ≤ K) : K ≤ R :=
  by linarith only [a.advance,big,one_le_pow₀ (n:=2) big,sq_nonneg (K-1)]

theorem gap (big : 1 ≤ K) (tall : 2*K ≤ L) (mid : M*L ≤ U) (late : R*U ≤ H) :
    Gap L U H K ξ := by
  have pl : 1 ≤ L := by linarith only [tall,big]
  have pu : 2*L ≤ U := (mul_le_mul_of_nonneg_right a.expand (zero_le_one.trans pl)).trans mid
  have u : 0 ≤ U := by linarith only [pl,pu]
  have k := zero_le_one.trans big
  have r := big.trans (a.large big)
  have cap := (le_mul_of_one_le_left u r).trans late
  have ph : 0 < H := by linarith only [pu,pl,cap]
  have len : 1 ≤ U-L := by linarith only [pu,pl]
  refine ⟨zero_le_one.trans pl,cap,len,?_,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ ph]
    linarith only [mul_le_mul_of_nonneg_left late a.pos.le,mul_le_mul_of_nonneg_right a.last u,
      mul_nonneg (zero_le_one.trans pl) (sq_nonneg K)]
  · rw [div_le_iff₀ (zero_lt_one.trans_le len)]
    linarith only [mul_le_mul_of_nonneg_right a.first (zero_le_one.trans pl),
      mul_le_mul_of_nonneg_left mid a.pos.le,mul_le_mul_of_nonneg_left pl k]
  · rw [← mul_div_assoc,div_le_iff₀ ph,one_mul]
    linarith only [mul_le_mul_of_nonneg_right (a.large big) u,late,
      mul_nonneg (zero_le_one.trans pl) k]

end Ratios

end Tall
end Voronoi.Exponent
