import Voronoi.FixedWidth.Length

/-!
# At the initial mark the measured pressure is within a factor two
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

/-- The two methods of producing a turn have the same output. A later
comparison uses only a short displacement with a small transverse part. -/
def Faces (S : Sample R3 χ) (c ε J H d : ℝ) (i : Finset S.label) (x : S.label) (V : R3) :=
  ∀ j ∈ S.M, ∀ y ∈ j, ∀ u ∈ i,
    ‖S.Q j y-S.Q i x‖ ≤ 2*(ε/100000)*d →
    ‖Height.h (S.L u).u (S.Q j y-S.Q i x)‖ ≤ ε/100*H →
    Scales.Trigger J c (pressure H d) (S.r i) (S.r j) ‖normal S i x-normal S j y‖ →
    pressure H d ≤ 32000*S.r i*‖normal S i x-normal S j y‖ ∧
      ‖normal S i x-normal S j y‖ ≤ 8*inner ℝ V (normal S i x-normal S j y)

namespace Data
variable (p : Data S c ε η J H δ a t)
include p

theorem measured (m : i ∈ S.M) :
    t i/2 ≤ pressure H (S.d i) ∧ pressure H (S.d i) ≤ t i := by
  have b := p.range _ m
  have e : t i*(a i*S.d i) = (S.d i)^2 := by rw [← mul_assoc,← p.size _ m,sq]
  unfold pressure
  constructor
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [le_div_iff₀ p.pos,mul_comm (t i) H]
    linarith only [e,mul_le_mul_of_nonneg_left b.1 (p.pt _ m).le]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ p.pos]
  linarith only [e,mul_le_mul_of_nonneg_left b.2 (p.pt _ m).le]

theorem initial (m : i ∈ S.M) (h : x ∈ i) :
    ∃ V, ‖V‖ = 1 ∧ Faces S c ε J H (S.d i) i x V := by
  have start := PathData.start (a:=a) m h
  obtain ⟨V,l⟩ := start.force p.setup p.cap (by linarith only [p.setup.ph])
    (p.pa _ m) (p.pt _ m) (p.size _ m) (p.toGroup.obstacle p.choice m h) start.start
  refine ⟨V,l.unit,?_⟩
  intro j mj y hy u hu near across g
  have k := p.measured m
  have test : Scales.Trigger J c (t i/2) (S.r i) (S.r j) ‖normal S i x-normal S j y‖ := by
    rcases g with r|⟨r,s⟩
    · exact .inl r
    exact .inr ⟨k.1.trans r,k.1.trans s⟩
  have span : Span S (insert (j,y) {(i,x)}) (a i) (ε*S.d i) (S.Q i x) (S.Q j y) := by
    refine Span.project (mem_insert_of_mem start.start) ?_ ?_
    · linarith only [near,mul_pos p.setup.pe (S.positive_d _ m)]
    let D := S.Q j y-S.Q i x
    have r := mul_le_mul (p.near _ m _ h _ hu) near (norm_nonneg _)
      (by linarith only [p.pa _ m] : 0 ≤ 8*a i)
    change ‖Height.h (S.L x).u D‖ ≤ _
    change ‖Height.h (S.L u).u D‖ ≤ _ at across
    change ‖(S.L x).u-(S.L u).u‖*‖D‖ ≤ _ at r
    linarith only [r,across,Bundle.projection (S.L x).unit (S.L u).unit D,
      mul_le_mul_of_nonneg_left (p.range _ m).1 p.setup.pe.le,mul_pos p.setup.pe p.pos]
  obtain ⟨b,e⟩ := l.apply (j,y) ⟨mj,hy⟩ span test
  exact ⟨k.2.trans b,e⟩

end Data

end
end Voronoi.FixedWidth
