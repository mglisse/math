import Voronoi.FixedWidth.Detect

/-!
# Forcing a large change without controlling the transverse sign
-/

namespace Voronoi.FixedWidth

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
variable {e a : ℝ} {M₀ N₀ U₀ Z₀ F₀ V₀ : R3}

open Paths (Contact Span aim dir loc Route valid energy)
variable {C₀ : Finset (Contact S)} {p₀ p₁ p₂ : Contact S}

private theorem observe (hi : i ∈ S.M) (mx : x ∈ i) (hj : j ∈ S.M) (my : y ∈ j)
    (near : ‖S.Q j y-S.Q i x‖ ≤ S.d i)
    (gap : 1000*S.r i ≤ S.r j)
    (width : ∀ u ∈ i, ‖Height.h (S.L x).u (S.Q i u-S.Q i x)‖ ≤ b*S.d i)
    (axis : |inner ℝ (S.L x).u (normal S i x-normal S j y)| ≤ E/250)
    (slack : inner ℝ (normal S j y) (S.Q j y-S.Q i x) ≤ S.d i*E/250)
    (eq : E = S.d i/S.r i + S.d i/S.r j + 32*b*‖normal S i x-normal S j y‖) :
    S.d i ≤ 40*b*S.r i*‖normal S i x-normal S j y‖ := by
  obtain ⟨u,a,t⟩ := Travel.distant hi x
  let D := S.d i
  let X := S.Q i x
  let Y := S.Q j y
  let P := S.Q i u
  let M := normal S i x
  let N := normal S j y
  let A := D/S.r i
  let B := D/S.r j
  have pi := S.positive_r _ hi
  have pj := S.positive_r _ hj
  have pd : 0 < D := S.positive_d _ hi
  have pa : 0 < A := div_pos pd pi
  have z : 1000*B ≤ A := by
    unfold B A
    rw [← mul_div_assoc,div_le_div_iff₀ pj pi]
    linarith only [mul_le_mul_of_nonneg_left gap pd.le]
  have wide := Aspect.span hi mx a
  have first : D*A ≤ 8*inner ℝ M (P-X) := by
    apply le_of_mul_le_mul_left _ pi
    change S.r i*(S.d i*(S.d i/S.r i)) ≤
      S.r i*(8*inner ℝ (normal S i x) (S.Q i u - S.Q i x))
    linarith only [pow_le_pow_left₀ (S.positive_d _ hi).le t 2,chord hi mx a,
      congrArg (·*S.d i) (mul_div_cancel₀ (S.d i) pi.ne')]
  have second : inner ℝ N (P-Y) ≤ 2*D*B := by
    have r : ‖P-Y‖ ≤ 2*D := by
      have l : ‖X-Y‖ ≤ D := (norm_sub_rev ..).trans_le near
      have q : ‖P-X‖ ≤ D := wide
      linarith only [l,q,norm_sub_le_norm_sub_add_norm_sub P X Y]
    have f : 2*S.r j*inner ℝ N (P-Y) ≤ ‖P-Y‖^2 := support hj my i u
    apply le_of_mul_le_mul_left _ pj
    unfold B
    linarith only [f,pow_le_pow_left₀ (norm_nonneg _) r 2,
      congrArg (·*D) (mul_div_cancel₀ D pj.ne')]
  have leg : Span S {(i,x)} b D X P :=
    Span.project (p₀:=(i,x)) (mem_singleton_self _) wide (width u a)
  have f : 0 ≤ E/250 := (abs_nonneg _).trans axis
  have m := leg.test (M-N) (E/250) f (fun p h => by rw [mem_singleton.mp h]; exact axis)
  rw [real_inner_comm (M-N),inner_sub_left] at m
  have w := (abs_le.mp m).2
  rw [show P-Y = (P-X)-(Y-X) by abel,inner_sub_right] at second
  have l : inner ℝ N (Y-X) ≤ D*E/250 := slack
  have size : E = A+B+32*b*‖M-N‖ := eq
  have cost : A ≤ 40*b*‖M-N‖ := by
    apply le_of_mul_le_mul_left _ pd
    linarith only [first,second,w,l,mul_le_mul_of_nonneg_left z pd.le,
      congrArg (D*·) size,mul_pos pd pa]
  change D ≤ 40*b*S.r i*‖M-N‖
  exact ((div_le_iff₀ pi).mp cost).trans_eq (by ring)

/-- b may be larger than the ratio h/d at the first contact.
All that is required is an upper bound on the width. -/
theorem magnitude (h : Route S C₀ p₀ b δ) (s : Setup c ε η J)
    (pb : 0 < b) (le : δ ≤ ε)
    (width : ∀ u ∈ p₀.1, ‖Height.h (dir S p₀) (S.Q p₀.1 u-loc S p₀)‖ ≤ b*S.d p₀.1)
    (m : p₁ ∈ C₀) (v : valid S p₂)
    (extra : Span S (insert p₂ C₀) b (ε*S.d p₀.1) (loc S p₀) (loc S p₂))
    (gap : 2000*S.r p₁.1 ≤ S.r p₂.1) :
    S.d p₀.1 ≤ 200*b*S.r p₁.1*‖aim S p₁-aim S p₂‖ := by
  obtain ⟨mi,mx⟩ := h.good
  obtain ⟨mj,my⟩ := v
  have g := h.add_one pb s le ⟨mj,my⟩ extra
  have z := g.bounds s (mem_insert_of_mem h.start) (mem_insert_self ..)
  have pd := S.positive_d _ mi
  have f := within_band mi (h.ok _ m).1 (h.band _ m).symm
  have n : ‖loc S p₂-loc S p₀‖ ≤ S.d p₀.1 :=
    extra.near.trans (mul_le_of_le_one_left pd.le (s.ec.trans s.cap))
  have a : 1000*S.r p₀.1 ≤ S.r p₂.1 := by linarith only [f,gap]
  have e := g.pe
  have t := mul_le_mul_of_nonneg_right s.tiny e.le
  have w : S.d p₀.1 ≤ 40*b*S.r p₀.1*‖aim S p₀-aim S p₂‖ := by
    refine observe (E:=energy S p₀ p₂ b) mi mx mj my n a width (z.1.trans ?_) (z.2.trans ?_) rfl
    · linarith only [t]
    linarith only [mul_le_mul_of_nonneg_left t pd.le,
      mul_le_mul_of_nonneg_right s.sq (mul_pos pd e).le]
  have t' := h.normal _ m
  rw [norm_sub_rev] at t'
  have p := mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub (aim S p₀) (aim S p₁) (aim S p₂))
    (mul_pos pb (S.positive_r _ mi)).le
  have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f pb.le)
    (norm_nonneg (aim S p₁-aim S p₂))
  have e' : δ ≤ 1/1000 := by linarith only [le,s.ec,s.tiny]
  linarith only [w,t',p,u,mul_le_mul_of_nonneg_right e' pd.le,pd]

end
end Voronoi.FixedWidth

