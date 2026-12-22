import Voronoi.Breadth.Rise

/-!
# Monotone turning across scales of effective diameter or radius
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

structure Turns (c D r R : ℝ) (N O : R3) (a b : ℝ) : Prop where
  band : r ≤ 2*R
  move : c*D ≤ 4*r*‖N-O‖
  lo : c*‖N-O‖ ≤ a-b
  hi : a-b ≤ ‖N-O‖

/-- At the reverse radius gap it is the larger patch which forces
the turn. The smaller patch cannot admit this direction of motion. -/
private theorem impossible (p : Setup c ε η J)
    (pr : 0 < r) (q : 0 < R) (pd : 0 < D) (pe : 0 < E)
    (a : Force c D r R N O V) (b : c*E ≤ 4*R*‖O-N‖)
    (size : 16384*D < η*E) (v : ‖V-W‖ ≤ 2*c)
    (turn : 30*c*‖O-N‖ ≤ inner ℝ W (O-N)) : False := by
  rw [norm_sub_rev O] at b turn
  have pc := p.pos
  have low : D ≤ c*c*R*‖N-O‖ := by
    linarith only [mul_le_mul_of_nonneg_right p.eh pe.le,size,
      mul_le_mul_of_nonneg_right p.small pe.le,mul_le_mul_of_nonneg_left b (mul_pos pc pc).le,pd]
  have z := (real_inner_le_norm (V-W) (N-O)).trans
    (mul_le_mul_of_nonneg_right v (norm_nonneg _))
  rw [inner_sub_left] at z
  rw [← neg_sub N,inner_neg_right] at turn
  have pos : 0 < ‖N-O‖ :=
    pos_of_mul_pos_right ((mul_pos pc pe).trans_le b) (by positivity)
  linarith only [turn,z,a.allow p pd pr q low,mul_pos pc pos]

theorem turns (p : Setup c ε η J)
    (mi : i ∈ S.M) (mx : x ∈ i) (mj : j ∈ S.M) (my : y ∈ j)
    (pd : 0 < D) (pe : 0 < E)
    (f : Useful S c ε D i x V) (g : Useful S c ε E j y W)
    (cap : ‖normal S i x-normal S j y‖ ≤ c)
    (a : ‖S.Q j y-S.Q i x‖ ≤ 2*ε*D) (b : ‖S.Q i x-S.Q j y‖ ≤ 2*ε*E)
    (far : J*S.r i ≤ S.r j ∨ 16384*D < η*E)
    (bands : J*S.r i ≤ S.r j ∨ J*S.r j ≤ S.r i ∨ Guard.band S i = Guard.band S j)
    (color : Guard.band S i = Guard.band S j → 16384*D < η*E →
      J*D ≤ max ‖S.Q i x-S.Q j y‖ (S.r i*‖normal S i x-normal S j y‖))
    (v : ‖V-T‖ ≤ c) (u : ‖W-T‖ ≤ c) (t : ‖T‖ = 1) :
    Turns c D (S.r i) (S.r j) (normal S i x) (normal S j y)
      (inner ℝ T (normal S i x)) (inner ℝ T (normal S j y)) := by
  have r := S.positive_r _ mi
  have s := S.positive_r _ mj
  have h := f.push j mj y my a
  have k : S.r i ≤ 2*S.r j ∧ Rising c D (S.r i) (normal S i x) (normal S j y) V := by
    by_cases q : J*S.r i ≤ S.r j
    · exact ⟨by linarith only [q,mul_le_mul_of_nonneg_right p.high r.le,r],
        h.rise p f.unit pd r s q⟩
    have d := far.resolve_left q
    rcases bands.resolve_left q with l|l
    · have h₀ : S.r j ≤ 2*S.r i := by
        linarith only [l,mul_le_mul_of_nonneg_right p.high s.le,s]
      have z := (g.push _ mi _ mx b).rise p g.unit pe s r l
      have z₀ := g.turn p mj my mi mx pe (by rwa [norm_sub_rev]) b h₀ z
      exact False.elim (impossible p r s pd pe h z.1 d
        (by linarith only [norm_sub_le_norm_sub_add_norm_sub V T W,norm_sub_rev T W,v,u]) z₀)
    have z := within_band mi mj l
    have low : ‖S.Q i x-S.Q j y‖ < J*D := by
      rw [norm_sub_rev]
      linarith only [a,mul_le_mul_of_nonneg_right p.high pd.le,
        mul_le_mul_of_nonneg_right (p.ec.trans p.cap) pd.le,pd]
    exact ⟨z,h.same p pd r s z ((le_max_iff.mp (color l d)).resolve_left low.not_ge)⟩
  have z := f.turn p mi mx mj my pd cap a k.1 k.2
  have r₀ := (real_inner_le_norm (V-T) (normal S i x-normal S j y)).trans
    (mul_le_mul_of_nonneg_right v (norm_nonneg _))
  rw [inner_sub_left] at r₀
  refine ⟨k.1,k.2.1,?_,?_⟩
  · rw [← inner_sub_right]
    linarith only [z,r₀,mul_nonneg p.pos.le (norm_nonneg (normal S i x-normal S j y))]
  rw [← inner_sub_right]
  simpa only [t,one_mul] using real_inner_le_norm T (normal S i x-normal S j y)

end
end Voronoi.Breadth
