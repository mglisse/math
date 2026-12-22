import Voronoi.Paths.Slack

/-!
# A maximum over all axes in the path
-/

namespace Voronoi.Paths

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
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

private theorem absorb (s : Setup c ε η J) (pd : 0 < D) (pe : 0 < E) (nm : 0 ≤ M)
    (h : c/2*D*M ≤ 8*ε*D*(M+E)+c*c*D*E) : M ≤ 4*c*E := by
  have a : 64*ε ≤ c := by linarith only [s.small,s.cube,s.sq,s.pe]
  have b : 16*ε ≤ c*c := by linarith only [s.small,s.cube,s.pe]
  apply le_of_mul_le_mul_left _ (mul_pos s.pos pd)
  linarith only [h,mul_le_mul_of_nonneg_right a (mul_nonneg pd.le nm),
    mul_le_mul_of_nonneg_right b (mul_pos pd pe).le]

namespace Cluster
variable (p : Cluster S C₀ Q b D E ε)
include p

theorem absolute (h : p₁ ∈ C₀) (l : p₂ ∈ C₀) (s : Setup c ε η J) :
    c/2*D*|inner ℝ (dir S p₁) (aim S p₂)| ≤
      inner ℝ (aim S p₂) (loc S p₂-loc S p₁)+c*c*D*E := by
  have pc := s.pos
  have pd := p.pd
  have t := abs_of_pos (by positivity : 0 < c/2*D)
  rcases le_total 0 (inner ℝ (dir S p₁) (aim S p₂)) with g|g
  · rw [abs_of_nonneg g]
    exact p.shifted h l s t
  rw [abs_of_nonpos g,mul_neg,← neg_mul]
  exact p.shifted h l s ((abs_neg _).trans t)

/-- All contacts in one path can use the same upper bound. -/
theorem axes (s : Setup c ε η J) : Major S C₀ (4*c*E) := by
  intro x hx y hy
  let f := fun z : Contact S × Contact S => |inner ℝ (dir S z.1) (aim S z.2)|
  obtain ⟨⟨a,b⟩,m,h⟩ := Finset.exists_max_image (C₀ ×ˢ C₀) f
    ⟨(x,y),mem_product.mpr ⟨hx,hy⟩⟩
  obtain ⟨ha,hb⟩ := mem_product.mp m
  have r : Major S C₀ (f (a,b)) := fun i mi j mj => h (i,j) (mem_product.mpr ⟨mi,mj⟩)
  have f₀ : 0 ≤ f (a,b) := abs_nonneg _
  refine (r _ hx _ hy).trans (absorb s p.pd p.pe f₀ ?_)
  exact (p.absolute ha hb s).trans (add_le_add_left (p.slack ha hb s r f₀) _)

theorem bounds (s : Setup c ε η J) (h : p₁ ∈ C₀) (l : p₂ ∈ C₀) :
    |inner ℝ (dir S p₁) (aim S p₁-aim S p₂)| ≤ 4*c*E ∧
      inner ℝ (aim S p₂) (loc S p₂-loc S p₁) ≤ 4*c*c*D*E := by
  have major := p.axes s
  constructor
  · rw [inner_sub_right,show inner ℝ (dir S p₁) (aim S p₁) = 0 from normal_orth _ _ _,
      zero_sub,abs_neg]
    exact major _ h _ l
  have pc := s.pos
  have pe := p.pe
  have a : 4*c*E ≤ E := by
    linarith only [pe,mul_le_mul_of_nonneg_right s.tiny pe.le]
  have b : 4*ε ≤ c*c := by linarith only [s.small,s.cube,s.pe]
  linarith only [p.slack h l s major (by positivity),
    mul_le_mul_of_nonneg_left a (mul_pos s.pe p.pd).le,
    mul_le_mul_of_nonneg_right b (mul_pos p.pd pe).le]

end Cluster

end
end Voronoi.Paths
