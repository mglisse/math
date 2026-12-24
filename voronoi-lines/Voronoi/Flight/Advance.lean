import Voronoi.Flight.Normalize

/-!
# A single long chord can control later visits
-/

namespace Voronoi.Flight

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
open Travel
variable {H₀ h ℓ α β γ : ℝ}

theorem along (m : Paths.Measurements S a t) (small : 2*K*a i ≤ 1) (kp : 0 < K)
    (mi : i ∈ S.M) (h : x ∈ i) (l : y ∈ i) (big : S.d i ≤ K*‖S.Q i y-S.Q i x‖) :
    S.d i / K ≤ 3*|inner ℝ (S.L y).u (S.Q i y-S.Q i x)| := by
  have u := Height.split (S.L y).u (S.Q i x-S.Q i y)
  have f := norm_add_le (Height.h (S.L y).u (S.Q i x-S.Q i y))
    (Height.z (S.L y).u (S.Q i x-S.Q i y) • (S.L y).u)
  rw [u,norm_smul,(S.L y).unit,mul_one,Real.norm_eq_abs,norm_sub_rev,Height.alt] at f
  rw [← neg_sub (S.Q i x),inner_neg_right,abs_neg]
  apply (div_le_iff₀ kp).mpr
  linarith only [mul_le_mul_of_nonneg_left f kp.le,big,
    mul_le_mul_of_nonneg_left (m.across mi l h) kp.le,
    mul_le_mul_of_nonneg_right small (S.positive_d _ mi).le,S.positive_d _ mi]

structure Ready (S : Sample R3 χ) (K T L : ℝ) (a t : Finset S.label → ℝ) : Prop
    extends Paths.Measurements S a t where
  large : 1 ≤ K
  unit : 0 < L
  window : T = scale K*L
  small : ∀ i ∈ S.M, 2*K*a i ≤ 1
  aligned : Aligned S 1
  bands : BandGap (100000000*K) S

namespace Ready
variable (p : Ready S K T L a t) (g : Visit S L i j x)
include p

theorem kp : 0 < K := by linarith only [p.large]

include g

theorem rise : 100000000*K*S.r i ≤ S.r j :=
  p.bands _ g.first _ g.last (Plateaus.bands (S.positive_r _ g.first)
    (by linarith only [g.far,S.positive_r _ g.first]))

theorem later : Return S K T i j x := by
  have f : L ≤ T := by
    rw [p.window]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (scale_one p.large) p.unit.le
  exact ⟨g.last,g.b,by linarith only [p.rise g,mul_pos p.kp (S.positive_r _ g.first)],
    by linarith only [f,g.close,p.unit],g.span.trans f⟩

theorem advance (l : y ∈ i) (o : Bool)
    (sig : orient o (inner ℝ (S.L y).u (S.Q i y-S.Q i x)) ≤ 0)
    (f : S.d i ≤ K*‖S.Q i y-S.Q i x‖ ∧
      T*Bundle.gap (S.L y).u (S.L x).u ≤ K*S.d i ∧
      T*width S i x y*S.r i ≤ K*S.r j*S.d i^2) :
    1000000*S.d i ≤ orient o (step S i j x) := by
  let D := S.d i/K
  let A := S.r j*D/S.r i
  have v := p.aligned _ g.first _ l _ g.first _ g.a
  have u : Comparison K T L (S.r i) (S.r j) (S.d i) (width S i x y)
      ‖(S.L y).u-(S.L x).u‖ ‖normal S i x-normal S j x‖ (step S i j x) D A := by
    refine ⟨p.large,p.unit,p.window,S.positive_r _ g.first,S.positive_d _ g.first,norm_nonneg _,
      ⟨norm_nonneg _,v⟩,norm_nonneg _,p.rise g,g.close,(length S i j x).symm.trans_le g.span,
      ?_,f.2.2,(mul_div_cancel₀ _ p.kp.ne').symm,div_mul_cancel₀ _ (S.positive_r _ g.first).ne'⟩
    rw [← gap_small (S.L y).unit (S.L x).unit v]
    exact f.2.1
  have jump : Jump S i j x y D A := ⟨g.first,g.last,g.a,g.b,l,u.dp,u.time,
    by linarith only [u.gain,u.size,Aspect.span g.first g.a l],along p.toMeasurements (p.small _ g.first) p.kp g.first g.a l f.1,
    u.tilt,u.turn⟩
  linarith only [jump.signed sig u.sign,u.gain,u.size]

omit g in
theorem run (h : ChosenAt S K T i) (b : x ∈ i) : ∃ o, Runs S L i x o := by
  obtain ⟨y,l,q⟩ := h _ b
  obtain ⟨o,w⟩ : ∃ o, orient o (inner ℝ (S.L y).u (S.Q i y-S.Q i x)) ≤ 0 := by
    rcases le_total (inner ℝ (S.L y).u (S.Q i y-S.Q i x)) 0 with z|z
    · exact ⟨true,z⟩
    exact ⟨false,neg_nonpos.mpr z⟩
  exact ⟨o,fun _ e => p.advance e l o w (q _ (p.later e))⟩

omit g in
theorem strides (h : Chosen S K T) : Strides S L :=
  fun _ m _ b => p.run (h _ m) b

end Ready

end
end Voronoi.Flight
