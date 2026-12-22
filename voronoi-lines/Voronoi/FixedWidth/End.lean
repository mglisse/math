import Voronoi.FixedWidth.Initial

/-!
# A turn at the last contact of a nonempty path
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
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

namespace Data
variable (p : Data S c ε η J H δ a t)
include p

theorem high : 2000 ≤ J := by
  linarith only [p.setup.band,mul_le_mul_of_nonneg_right p.setup.sq p.setup.jp.le,
    mul_le_mul_of_nonneg_right p.setup.tiny p.setup.jp.le]

theorem loan (m : k ∈ S.M) (mi : i ∈ S.M)
    (g : Reach (Link S 2 δ (travel H δ ∘ S.d)) k n i)
    (cost : 2*(n*δ) ≤ η) (ne : i ≠ k) (hx : x ∈ i) :
    Loan S i x H (fraction δ*S.d k) ε := by
  have v := ((reached g).resolve_left ne).2
  obtain ⟨z,hz,C,path,b,endpoints⟩ := p.steps.follow m g hx
  have d := S.positive_d _ m
  have f := mul_pos p.pf d
  refine ⟨p.pos,p.le mi,fun _ l _ h => p.width mi l h,p.tiny mi m v,mi,hx,
    C,(k,z),path.more (div_pos p.pos f) (by linarith only [cost,p.setup.eh]),b,?_,?_,
    endpoints.resolve_left ne⟩
  · change 200*(fraction δ*S.d k) ≤ S.d k
    linarith only [mul_le_mul_of_nonneg_right p.shrink d.le]
  intro u hu
  refine (p.toMeasurements.across m hz hu).trans ((p.range _ m).2.trans ?_)
  change 2*H ≤ H/(fraction δ*S.d k)*S.d k
  rw [div_mul_eq_mul_div,le_div_iff₀ f]
  linarith only [mul_le_mul_of_nonneg_right p.shrink (mul_pos p.pos d).le,mul_pos p.pos d]

theorem borrower (mi : i ∈ S.M) (hx : x ∈ i) (h : Loan S i x H D ε) :
    ∃ V, ‖V‖ = 1 ∧ Faces S c ε J H D i x V := by
  have u : ∀ v ∈ i, ‖(S.L x).u-(S.L v).u‖ ≤ 1/1000 := by
    intro v hv
    linarith only [p.near _ mi _ hx _ hv,p.small _ mi,p.setup.tiny]
  obtain ⟨v,hv,w,hw,d⟩ := (p.band _ mi).1
  rw [one_mul] at d
  obtain ⟨V,q⟩ := probe u (H:=H) ⟨v,hv,w,hw,(p.range _ mi).1.trans d⟩
  refine ⟨_,q.unit p.pos,?_⟩
  intro j mj y hy z hz near across g
  have f : ‖normal S i x-normal S j y‖ ≤ 1/100 := by
    linarith only [p.cap _ mi _ hx _ mj _ hy,p.setup.tiny]
  obtain ⟨r,s⟩ := h.turn p.setup p.high mj hy q
    (by linarith only [near,mul_pos p.setup.pe h.pe]) hz
    (by linarith only [across,mul_pos p.setup.pe p.pos]) f g
  constructor
  · unfold pressure
    linarith only [r,div_pos (sq_pos_of_pos h.pe) p.pos]
  linarith only [s,norm_nonneg (normal S i x-normal S j y)]

end Data

end
end Voronoi.FixedWidth
