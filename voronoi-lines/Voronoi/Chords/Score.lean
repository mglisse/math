import Voronoi.Chords.Relative

/-!
# The score in the direction of a relative offset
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

theorem leg_view (S : Sample R3 χ) (x z : S.label) (i : Finset S.label) :
    inner ℝ (leg S x z) (S.X i) = inner ℝ (S.L z).p (S.X i) -
      inner ℝ (S.L x).p (S.X i) + (S.L z).station (S.L x).p * (S.L z).station (S.X i) := by
  rw [leg,Site.foot,Site.atStation,inner_sub_left,inner_add_left,real_inner_smul_left]
  unfold Site.station
  ring

theorem scalar (S : Sample R3 χ) (x z : S.label) (i : Finset S.label) :
    4*((S.L z).station (S.L x).p) * (S.L z).station (S.X i) ≤
      4*‖(S.L x).p‖^2 + ((S.L z).station (S.X i))^2 := by
  have t := abs_real_inner_le_norm (S.L z).u (S.L x).p
  rw [(S.L z).unit,one_mul] at t
  have a := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs] at a
  unfold Site.station
  linarith only [a,sq_nonneg (2*inner ℝ (S.L z).u (S.L x).p-inner ℝ (S.L z).u (S.X i))]

variable (p : Mixed S c i x y)
include p

theorem apply_score (z : S.label) :
    4*inner ℝ (leg S x z) (view S i) + ‖S.X i‖*aim S i z^2 ≤
      4*arm S x z^2/‖S.X i‖ + 10*‖S.Q i x‖^2/‖S.X i‖ := by
  have s : (S.L z).score (S.X i) ≤ (S.L x).score (S.X i) :=
    (S.s.mark _ p.mem).wins.win p.hit.left z
  unfold Site.score at s
  have a := pow_le_pow_left₀ (norm_nonneg _) (offset_arm S x z) 2
  have e : ‖S.Q i x‖^2 = ‖(S.L x).p‖^2 + ((S.L x).station (S.X i))^2 :=
    (S.L x).station_norm _
  apply le_of_mul_le_mul_left _ p.length
  rw [mul_add,mul_add,mul_div_cancel₀ _ p.length.ne',mul_div_cancel₀ _ p.length.ne',
    mul_left_comm,p.dot,leg_view,← mul_assoc ‖S.X i‖ ‖S.X i‖,← sq,← mul_pow,p.station,sq_abs,e]
  linarith only [s,scalar S x z i,a,sq_nonneg (arm S x z - ‖(S.L x).p‖),
    sq_nonneg ‖(S.L x).p‖,sq_nonneg ((S.L x).station (S.X i))]

theorem win_cost (h : z ∈ i) (hx : ‖S.Q i x‖ ≤ d) (hz : ‖S.Q i z‖ ≤ d) :
    ‖S.X i‖ * |inner ℝ (leg S x z) (view S i)| ≤ 2*d^2 := by
  have s : (S.L z).score (S.X i) = (S.L x).score (S.X i) :=
    le_antisymm ((S.s.mark _ p.mem).wins.win p.hit.left z) ((S.s.mark _ p.mem).wins.win h x)
  unfold Site.score at s
  have ex : ‖S.Q i x‖^2 = ‖(S.L x).p‖^2 + ((S.L x).station (S.X i))^2 :=
    (S.L x).station_norm _
  have ez : ‖S.Q i z‖^2 = ‖(S.L z).p‖^2 + ((S.L z).station (S.X i))^2 :=
    (S.L z).station_norm _
  have a := (abs_mul ((S.L z).station (S.L x).p) ((S.L z).station (S.X i))).le
  have r : |(S.L z).station (S.L x).p| ≤ ‖S.Q i x‖ := by
    have e := abs_real_inner_le_norm (S.L z).u (S.L x).p
    rw [(S.L z).unit,one_mul] at e
    exact e.trans ((S.L x).sizes _).1
  have v := a.trans (mul_le_mul (r.trans hx)
    (((S.L z).sizes _).2.trans hz) (abs_nonneg _) ((norm_nonneg _).trans hx))
  have b := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have g := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [← abs_of_pos p.length,← abs_mul,p.dot,leg_view]
  refine abs_le.mpr ⟨?_,?_⟩ <;>
    linarith only [s,ex,ez,(abs_le.mp v).1,(abs_le.mp v).2,b,g,
      sq_nonneg ‖(S.L x).p‖,sq_nonneg ((S.L x).station (S.X i)),
      sq_nonneg ‖(S.L z).p‖,sq_nonneg ((S.L z).station (S.X i)),sq_nonneg d]

theorem win_dot (h : z ∈ i) :
    |inner ℝ (leg S x z) (view S i)| ≤ 100000 * mass S i := by
  apply le_of_mul_le_mul_left _ p.length
  rw [mul_left_comm _ (100000:ℝ),p.moment]
  linarith only [win_cost p h (p.size _ p.hit.left) (p.size _ h),sq_nonneg (S.d i)]

end
end Voronoi.Chords
