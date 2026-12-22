import Voronoi.Scales.Shift

/-!
# Radii cannot decrease along an incident pair of edges
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

open Synchrony

theorem Jump.large (p : Setup c ε η J) (h : Jump η B C) (pb : 0 < B) (pc : 0 < C) :
    32000*B ≤ c*C := by
  unfold Jump meshSize at h
  linarith only [h,pb,mul_le_mul_of_nonneg_right (p.eh.trans p.ec) pc.le]

theorem Jump.le (p : Setup c ε η J) (h : Jump η B C) (pb : 0 < B) (pc : 0 < C) : B ≤ C := by
  linarith only [h.large p pb pc,pb,mul_le_mul_of_nonneg_right p.cap pc.le]

def Tests (S : Sample R3 χ) (J c : ℝ) (t : Finset S.label → ℝ)
    (i : Finset S.label) (x : S.label) (j : Finset S.label) (y : S.label) (V : R3) :=
  Trigger J c (t i) (S.r i) (S.r j) ‖normal S i x-normal S j y‖ →
    Fall (t i) (S.r i) (normal S i x) (normal S j y) V

structure Later (S : Sample R3 χ) (J c η : ℝ) (t : Finset S.label → ℝ)
    (i : Finset S.label) (x : S.label) (j : Finset S.label) (y : S.label) (V : R3) : Prop where
  band : Guard.band S i ≤ Guard.band S j
  jump : Guard.band S i = Guard.band S j → Jump η (t i) (t j)
  test : Tests S J c t i x j y V

/-- Information for the angular test that does not involve the method
of assigning diameters. In particular it works for paths as well as grids. -/
structure Criteria (S : Sample R3 χ) (c ε η J : ℝ) (t w : Finset S.label → ℝ) : Prop where
  setup : Setup c ε η J
  aligned : Aligned S c
  cap : Common S c
  bands : BandGap J S
  pt : ∀ i ∈ S.M, 0 < t i
  strong : ∀ i ∈ S.M, 32000*w i ≤ t i
  lower : ∀ i ∈ S.M, S.d i ≤ w i

theorem Plan.criteria (p : Plan S K c ε η J a t w tag axis) :
    Criteria S c ε η J t w := by
  refine ⟨p.setup,p.aligned,p.cap,p.bands,p.pt,?_,p.lower⟩
  intro i mi
  rw [p.size _ mi,diam]
  have s : 32000*a (t i) ≤ 1 := by linarith only [p.small _ mi,p.setup.tiny]
  linarith only [mul_le_mul_of_nonneg_left s (p.pt _ mi).le]

namespace Criteria
variable (p : Criteria S c ε η J t w)
include p

theorem pos (m : i ∈ S.M) : 0 < w i := (S.positive_d _ m).trans_le (p.lower _ m)

theorem ordered (mi : i ∈ S.M) (mj : j ∈ S.M)
    (gap : Guard.band S i < Guard.band S j ∨ Jump η (t i) (t j))
    (h : Tests S J c t i x j y V) (z : Tests S J c t j y i x V) :
    Later S J c η t i x j y V := by
  refine ⟨?_,fun e => gap.resolve_left e.not_lt,h⟩
  by_contra! deny
  have r := p.bands _ mj _ mi deny
  have j₀ := p.pt _ mj
  have b := z (.inl r)
  have size := b.size
  rw [norm_sub_rev] at size
  have d := norm_nonneg (normal S i x-normal S j y)
  have r₀ : S.r j ≤ S.r i := by
    linarith only [r,mul_le_mul_of_nonneg_right p.setup.high (S.positive_r _ mj).le,
      S.positive_r _ mj]
  have low : t i ≤ c*S.r j*‖normal S i x-normal S j y‖ := by
    have e := (gap.resolve_left deny.not_gt).large p.setup (p.pt _ mi) j₀
    linarith only [e,mul_le_mul_of_nonneg_left size p.setup.pos.le]
  have a := h (Or.inr ⟨low.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left r₀ p.setup.pos.le) d),low⟩)
  have l := b.sign
  rw [norm_sub_rev] at l
  have k := pos_of_mul_pos_right (j₀.trans_le size)
    (mul_pos (by norm_num) (S.positive_r _ mj)).le
  linarith only [l,a.sign,k]

theorem good (mi : i ∈ S.M) (b : Guard.band S i ≤ Guard.band S j)
    (h : Fall (t i) (S.r i) (normal S i x) (normal S j y) V) :
    Reading.Good c V (reading S w i x) (reading S w j y) := by
  refine ⟨b,?_,?_⟩
  · have d : 0 ≤ S.r i*‖normal S i x-normal S j y‖ :=
      mul_nonneg (S.positive_r _ mi).le (norm_nonneg _)
    change c*w i/(4*S.r i) ≤ inner ℝ V (normal S i x)-inner ℝ V (normal S j y)
    rw [div_le_iff₀' (mul_pos (by norm_num) (S.positive_r _ mi))]
    linarith only [h.size,p.strong _ mi,mul_le_mul_of_nonneg_left h.sign (S.positive_r _ mi).le,
      mul_le_mul_of_nonneg_right p.setup.tiny (p.pos mi).le,d]
  change 2*c*‖normal S i x-normal S j y‖ ≤ inner ℝ V (normal S i x)-inner ℝ V (normal S j y)
  linarith only [h.sign,mul_le_mul_of_nonneg_right p.setup.tiny
    (norm_nonneg (normal S i x-normal S j y)),norm_nonneg (normal S i x-normal S j y)]

end Criteria

end
end Voronoi.Scales
