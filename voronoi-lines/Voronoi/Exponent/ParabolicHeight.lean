import Voronoi.Exponent.Parabola

/-!
# The two roles determine one normalized height

The errors below are in the individual normalized scores. Competition
between winners forces the vertical offsets in either role to agree
up to a uniform error. A tie across the two roles then pins the height.
-/

namespace Voronoi.Exponent.Mixed

variable {c K G X Y x y a b r e δ ξ : ℝ}

theorem offset_win (pc : 0 < c) (lower : c ≤ G) (win : Y ≤ X)
    (left : |X-(G*x+a)| ≤ δ) (right : |Y-(G*y+a)| ≤ δ) :
    y-x ≤ 2*δ/c := by
  rw [le_div_iff₀ pc]
  rcases le_total y x with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) pc.le).trans
      (mul_nonneg (by norm_num) ((abs_nonneg _).trans left))
  · linarith only [win,(abs_le.mp left).2,(abs_le.mp right).1,
      mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr h)]

theorem offsets_close {P Q H : ℝ} (pc : 0 < c) (lower : c ≤ G) (lower' : c ≤ H)
    (win : Y ≤ X) (win' : P ≤ Q)
    (left : |X-(G*x+a)| ≤ δ) (right : |Y-(G*y+a)| ≤ δ)
    (left' : |P-(H*x+a)| ≤ δ) (right' : |Q-(H*y+a)| ≤ δ) :
    |y-x| ≤ 2*δ/c := by
  rw [abs_le]
  exact ⟨by linarith only [offset_win pc lower' win' right' left'],
    offset_win pc lower win left right⟩

noncomputable def heightErr (c K δ : ℝ) := (2*δ+2*K*(2*δ/c))/c

theorem height_close {p q S T G₀ : ℝ}
    (pc : 0 < c) (upper : |G| ≤ K) (gap : c ≤ p-q)
    (eq : 2*(p-q)*G₀ = T^2-S^2)
    (left : |X-(G*x+S^2/2)| ≤ δ) (right : |X-(G*y+T^2/2)| ≤ δ)
    (lp : |x-p| ≤ 2*δ/c) (lq : |y-q| ≤ 2*δ/c) :
    |G-G₀| ≤ heightErr c K δ := by
  have pk := (abs_nonneg _).trans upper
  have a := mul_le_mul upper lp (abs_nonneg _) pk
  have b := mul_le_mul upper lq (abs_nonneg _) pk
  rw [← abs_mul,abs_le] at a b
  rw [heightErr,le_div_iff₀ pc]
  refine (mul_le_mul_of_nonneg_left gap (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (pc.trans_le gap),← abs_mul,abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,eq,(abs_le.mp left).1,
    (abs_le.mp left).2,(abs_le.mp right).1,(abs_le.mp right).2]

theorem height_positive {p q S T G₀ : ℝ} (pc : 0 < c)
    (lower : c ≤ G) (upper : G ≤ K) (gap : c ≤ p-q)
    (eq : 2*(p-q)*G₀ = T^2-S^2) (close : |G-G₀| ≤ c/2) :
    c/2 ≤ G₀ ∧ G₀ ≤ 2*K ∧ c^2 ≤ T^2-S^2 := by
  have g : c/2 ≤ G₀ := by linarith only [lower,(abs_le.mp close).2]
  exact ⟨g,by linarith only [lower,upper,pc,(abs_le.mp close).1],
    by linarith only [eq,mul_le_mul gap g (half_pos pc).le (pc.trans_le gap).le]⟩

section Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N v e₁ e₂ : E} {i j : Site E} {t H P : ℝ}

open Height

/-- Enough information at one center to apply (49) to a whole family. -/
structure Window (N X w : E) (t H G K ξ : ℝ) : Prop where
  polar : ∃ v, Polar N X v t H G ∧ ‖v-w‖ ≤ ξ
  unit : ‖w‖ = 1
  bound : |G| ≤ K
  tiny : (K+2)*ξ ≤ 1

variable {O W Z : E} {t' G' : ℝ}

theorem Window.estimate (h : Window N O W t H G K ξ)
    (info : Nearby N e₁ i t H ξ) (P : ℝ) :
    |normScore N O t P i-(G*offset N H P i+(inner ℝ e₁ W)^2/2)| ≤ scoreErr K ξ := by
  obtain ⟨v,p,close⟩ := h.polar
  exact info.score p P h.unit close h.bound h.tiny

theorem Window.compare (h : Window N O W t H G K ξ)
    (k : Window N Z W t' H G' K ξ)
    (pc : 0 < c) (low : c ≤ G) (low' : c ≤ G') (P : ℝ)
    (l : Nearby N e₁ i t H ξ) (r : Nearby N e₁ j t H ξ)
    (l' : Nearby N e₁ i t' H ξ) (r' : Nearby N e₁ j t' H ξ)
    (win : j.score O ≤ i.score O) (win' : i.score Z ≤ j.score Z) :
    |offset N H P j - offset N H P i| ≤ 2*scoreErr K ξ/c :=
  offsets_close pc low low' (normScore_win N t P win) (normScore_win N t' P win')
    (h.estimate l P) (h.estimate r P) (k.estimate l' P) (k.estimate r' P)

theorem Window.tie {p q G₀ : ℝ} (h : Window N O W t H G K ξ)
    (pc : 0 < c) (gap : c ≤ p-q)
    (eq : 2*(p-q)*G₀ = (inner ℝ e₂ W)^2-(inner ℝ e₁ W)^2)
    (l : Nearby N e₁ i t H ξ) (r : Nearby N e₂ j t H ξ)
    (lp : |offset N H P i-p| ≤ 2*scoreErr K ξ/c)
    (lq : |offset N H P j-q| ≤ 2*scoreErr K ξ/c)
    (e : i.score O = j.score O) :
    |G-G₀| ≤ heightErr c K (scoreErr K ξ) := by
  have f : normScore N O t P i = normScore N O t P j := by simp only [normScore,e]
  have z := h.estimate r P
  rw [← f] at z
  exact height_close pc h.bound gap eq (h.estimate l P) z lp lq

end Frame
end Voronoi.Exponent.Mixed
