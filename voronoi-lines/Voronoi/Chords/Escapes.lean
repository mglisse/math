import Voronoi.Chords.Long

/-!
# A large jump or bounded partner offsets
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

variable {L : ℝ}

theorem ordered (p : 0 < c) (k : c ≤ 1) (a : 0 < d) (b : 0 < D) (e : Jump c d D) : d ≤ D := by
  have t : c^3 ≤ 1 := pow_le_one₀ p.le k
  unfold Jump at e
  linarith only [e,mul_le_mul_of_nonneg_right t b.le,a]

namespace Long
variable (p : Long S c i j x y H L)
include p

theorem escape (s : LowPair S c i j x y x) (big : 1000000000000000 ≤ c^3*B)
    (l : B*Chords.slope S x y*S.d i ≤ H) (r : B*Chords.slope S x y*S.d j ≤ L) :
    c*S.d i ≤ 1000000000000*Chords.slope S x y*S.d j := by
  by_contra! h
  have pc := p.a.pc
  have a := p.a.ap
  have ps := p.a.ps
  have bp : 0 < B := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num) big) (pow_pos pc 3).le
  have ord := ordered pc p.a.cap p.a.pd p.b.pd s.jump
  have tiny : 1000000000000*Chords.slope S x y ≤ c := by
    apply le_of_mul_le_mul_right _ p.b.pd
    exact h.le.trans (mul_le_mul_of_nonneg_left ord pc.le)
  have late : aperture S j ≤ aperture S i := by
    linarith only [s.smaller,mul_le_mul_of_nonneg_right p.a.cap a.le,a]
  have budget : 1000000000*(mass S i+mass S j) ≤ c*B*mass S i := by
    apply le_of_mul_le_mul_left _ (pow_pos pc 2)
    linarith only [s.forward.1,mul_le_mul_of_nonneg_right big p.a.ma.le,
      mul_le_mul_of_nonneg_right p.a.unit_sq p.a.ma.le,p.a.ma]
  have use {g : ℝ} (z : B*Chords.slope S x y*S.d i ≤ g) :
      1000000000*Chords.slope S x y*(mass S i+mass S j) ≤ c*aperture S i*g := by
    have e := mul_le_mul_of_nonneg_left budget ps.le
    unfold mass at e
    unfold mass
    linarith only [e,mul_le_mul_of_nonneg_left z (mul_pos pc a).le]
  refine p.forbid ord ps s.turns.1 ?_ ?_ (use l)
    (use ((mul_le_mul_of_nonneg_left ord (mul_pos bp ps).le).trans r)) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right tiny a.le,mul_pos ps a]
  · linarith only [mul_le_mul_of_nonneg_right tiny p.b.ap.le,mul_pos ps p.b.ap,
      mul_le_mul_of_nonneg_left late pc.le]
  · have w : S.d i ≤ aperture S i * ‖S.X j‖ :=
      ord.trans (p.b.spread.symm.le.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right late p.b.length.le))
    linarith only [mul_le_mul_of_nonneg_right tiny p.a.pd.le,
      mul_le_mul_of_nonneg_left w pc.le]
  rw [mul_assoc c, mul_comm (aperture S i),p.a.spread]
  exact h.le

end Long

namespace Long
variable (p : Long S c i j x y H L)
include p

theorem impossible (s : HighPair S c i j x y) (big : 1000000000000000 ≤ c^3*B)
    (tiny : 1000000000000000*width S x y ≤ c^3*S.d i)
    (l : B*width S x y ≤ H) (r : B*width S x y ≤ L) : False := by
  have pc := p.a.pc
  have pw := p.a.pw
  have sq := pow_pos pc 2
  have bp : 0 < B := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num) big) (pow_pos pc 3).le
  have ord := ordered pc p.a.cap p.a.pd p.b.pd s.jump
  have t : c^3 ≤ c^2 := pow_le_pow_of_le_one pc.le p.a.cap (by decide)
  have size := big.trans (mul_le_mul_of_nonneg_right t bp.le)
  have budget : 1000000000*(mass S i+mass S j) ≤ c^2*B*mass S j := by
    linarith only [s.increasing,mul_le_mul_of_nonneg_right size p.b.ma.le,p.b.ma]
  have use {g : ℝ} (z : B*width S x y ≤ g) :
      1000000000*width S x y*(mass S i+mass S j) ≤ c^2*mass S j*g := by
    linarith only [mul_le_mul_of_nonneg_left budget pw.le,
      mul_le_mul_of_nonneg_left z (mul_pos sq p.b.ma).le]
  have upper : 1000000000000*width S x y ≤ c^2*S.d i := by
    linarith only [tiny,pw,mul_le_mul_of_nonneg_right t p.a.pd.le]
  have up : 1000000000000*width S x y ≤ c^2*S.d j :=
    upper.trans (mul_le_mul_of_nonneg_left ord sq.le)
  refine p.forbid ord pw s.turns.1 ?_ ?_ (use l) (use r) ?_ ?_
  · have g := mul_le_mul_of_nonneg_right upper p.a.ap.le
    have d := mul_le_mul_of_nonneg_left s.increasing sq.le
    unfold mass at d ⊢
    linarith only [g,d,mul_pos pw p.a.ap]
  · unfold mass
    linarith only [mul_le_mul_of_nonneg_right up p.b.ap.le,mul_pos pw p.b.ap]
  · rw [mul_assoc (c^2),mul_comm (mass S j),p.b.moment]
    linarith only [mul_le_mul_of_nonneg_right upper p.a.pd.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.a.pd.le ord 2) sq.le]
  apply le_of_mul_le_mul_right _ p.a.ap
  rw [mul_assoc (c^2*mass S j),p.a.spread,mass]
  apply le_of_mul_le_mul_left _ pc
  linarith only [mul_le_mul_of_nonneg_right tiny (mul_pos p.b.pd p.b.ap).le,
    mul_le_mul_of_nonneg_left s.early (mul_pos pw p.b.pd).le,
    mul_pos pw (mul_pos p.b.pd p.b.ap)]

end Long

end
end Voronoi.Chords
