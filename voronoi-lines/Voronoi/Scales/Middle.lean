import Voronoi.Scales.Order

/-!
# Using a middle observation on the later edge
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

theorem chain {X Y Z : Reading} (pc : 0 < c) (h : Reading.Good c V X Z)
    (k : Reading.Good c V Z Y) : Reading.Good c V X Y := by
  have v := mul_nonneg (show 0 ≤ 2*c by positivity) (norm_nonneg (Z.N-Y.N))
  have q := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub X.N Z.N Y.N)
    (show 0 ≤ 2*c by positivity)
  exact ⟨h.1.trans k.1,by linarith only [h.2.1,k.2.2,v],by linarith only [h.2.2,k.2.2,q]⟩

private theorem enough (p : Setup c ε η J) (pb : 0 < B) (nd : 0 ≤ d)
    (l : ρ ≤ 2*r) (u : ρ ≤ 2*R) (h : J*B ≤ 2*ρ*d) : Trigger J c B r R d := by
  have v : 100 ≤ c*J := by
    linarith only [p.band,mul_le_mul_of_nonneg_right p.sq p.jp.le]
  have z : 100*B ≤ 2*c*ρ*d := by
    linarith only [mul_le_mul_of_nonneg_left h p.pos.le,mul_le_mul_of_nonneg_right v pb.le]
  exact .inr ⟨by linarith only [z,pb,mul_le_mul_of_nonneg_right l (mul_nonneg p.pos.le nd)],
    by linarith only [z,pb,mul_le_mul_of_nonneg_right u (mul_nonneg p.pos.le nd)]⟩

/-- A directed comparison on incident edges, together with the
separation needed if the selected contact lies on the shared line. -/
structure Checked (S : Sample R3 χ) (J c η : ℝ) (t w : Finset S.label → ℝ)
    (i : Finset S.label) (x : S.label) (j : Finset S.label) (y : S.label) (V : R3) : Prop
    extends Later S J c η t i x j y V where
  apart : x = y → Guard.band S i = Guard.band S j →
    J*w i ≤ ‖S.Q i x-S.Q j y‖ ∨ J*t i ≤ S.r i*‖normal S i x-normal S j y‖

namespace Criteria
variable (p : Criteria S c ε η J t w)
include p

/-- The middle and final observations use the same line y. The
first observation may use a different line and a different edge. -/
theorem middle (mi : i ∈ S.M) (mk : k ∈ S.M) (mj : j ∈ S.M)
    (near : ‖S.Q k y-S.Q j y‖ ≤ 2*(ε/100000)*w k)
    (u : Later S J c η t i x k y V) (v : Checked S J c η t w k y j y V)
    (f : Tests S J c t i x j y V) :
    Reading.Good c V (reading S w i x) (reading S w j y) := by
  have b := u.band.trans v.band
  rcases b.eq_or_lt with e|e
  case inr => exact p.good mi b (f (Or.inl (p.bands _ mi _ mj e)))
  have d := u.band.antisymm (v.band.trans e.ge)
  have g := d.symm.trans e
  have pt := p.pt _ mk
  have pk := p.pos mk
  have small : ‖S.Q k y-S.Q j y‖ < J * w k := by
    linarith only [pk,near,mul_le_mul_of_nonneg_right p.setup.high pk.le,
      mul_le_mul_of_nonneg_right (p.setup.ec.trans p.setup.cap) pk.le]
  have far := (v.apart rfl g).resolve_left small.not_ge
  have a₀ := (u.jump d).le p.setup (p.pt _ mi) pt
  have l := within_band mk mi d.symm
  have r := within_band mk mj g
  have z := S.positive_r _ mk
  have hi := (mul_le_mul_of_nonneg_left a₀ p.setup.jp.le).trans far
  rcases le_total ‖normal S k y-normal S j y‖ (2*‖normal S i x-normal S j y‖) with h|h
  · have o := hi.trans (mul_le_mul_of_nonneg_left h z.le)
    exact p.good mi b (f (enough p.setup (p.pt _ mi) (norm_nonneg _) l r (by linarith only [o])))
  have low : ‖normal S k y-normal S j y‖ ≤ 2*‖normal S i x-normal S k y‖ := by
    have q := norm_sub_le_norm_sub_add_norm_sub (normal S k y) (normal S i x) (normal S j y)
    rw [norm_sub_rev (normal S k y) (normal S i x)] at q
    linarith only [h,q]
  have s : S.r k ≤ 2*S.r k := by linarith only [z]
  refine chain p.setup.pos (p.good mi u.band (u.test (enough p.setup (p.pt _ mi)
    (norm_nonneg _) l s ?_))) (p.good mk v.band (v.test (enough p.setup pt (norm_nonneg _) s r ?_)))
  · linarith only [hi,mul_le_mul_of_nonneg_left low z.le]
  linarith only [far,mul_pos p.setup.jp pt]

end Criteria

end
end Voronoi.Scales

