import Voronoi.Paths.Axes

/-!
# Adjoining an observation to a path of contacts
-/

namespace Voronoi.Paths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H K M R ρ κ η J L : ℝ}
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

/-- The budget δ measures both length in units of D and normal
variation in units of D/(32*b*r), using the initial sphere. -/
structure Route (S : Sample R3 χ) (C : Finset (Contact S)) (p : Contact S) (b δ : ℝ) : Prop where
  start : p ∈ C
  ok : ∀ q ∈ C, valid S q
  band : ∀ q ∈ C, Guard.band S q.1 = Guard.band S p.1
  normal : ∀ q ∈ C, 32*b*S.r p.1*‖aim S q-aim S p‖ ≤ δ*S.d p.1
  span : ∀ q ∈ C, Span S C b (δ*S.d p.1) (loc S p) (loc S q)

def energy (S : Sample R3 χ) (p q : Contact S) (b : ℝ) :=
  S.d p.1/S.r p.1 + S.d p.1/S.r q.1 + 32*b*‖aim S p-aim S q‖

namespace Route
variable (h : Route S C₀ p₀ b δ)
include h

theorem good : valid S p₀ := h.ok _ h.start

theorem more (pb : 0 < b) (le : δ ≤ ε) : Route S C₀ p₀ b ε := by
  have d := mul_le_mul_of_nonneg_right le (S.positive_d _ h.good.1).le
  exact ⟨h.start,h.ok,h.band,fun _ l => (h.normal _ l).trans d,
    fun _ l => (h.span _ l).more pb d⟩

theorem add_one (pb : 0 < b) (s : Setup c ε η J) (le : δ ≤ ε)
    (v : valid S p₂)
    (extra : Span S (insert p₂ C₀) b (ε*S.d p₀.1) (loc S p₀) (loc S p₂)) :
    Cluster S (insert p₂ C₀) (loc S p₀) b (S.d p₀.1) (energy S p₀ p₂ b) ε := by
  have d := S.positive_d _ h.good.1
  have r := S.positive_r _ h.good.1
  have r' := S.positive_r _ v.1
  have a := div_pos d r
  have y := div_pos d r'
  have w := mul_nonneg pb.le (norm_nonneg (aim S p₀-aim S p₂))
  have ep : 0 < energy S p₀ p₂ b := by unfold energy; positivity
  have base : S.d p₀.1/S.r p₀.1 ≤ energy S p₀ p₂ b := by
    unfold energy
    linarith only [y,w]
  have axis (p) (m : p ∈ insert p₂ C₀) : b*‖aim S p-aim S p₀‖ ≤ energy S p₀ p₂ b := by
    rcases mem_insert.mp m with rfl|e
    · rw [norm_sub_rev]
      unfold energy
      linarith only [w,a,y]
    refine le_trans ?_ base
    rw [le_div_iff₀ r]
    have low := mul_nonneg (mul_pos pb r).le (norm_nonneg (aim S p-aim S p₀))
    linarith only [h.normal _ e,low,
      mul_le_mul_of_nonneg_right (le.trans (s.ec.trans s.cap)) d.le,d]
  refine ⟨d,ep,?_,?_,?_,?_⟩
  · intro p m
    rcases mem_insert.mp m with rfl|e
    · exact v
    exact h.ok _ e
  · intro p m
    rcases mem_insert.mp m with rfl|e
    · unfold energy
      linarith only [w,a,y]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left base (by norm_num))
    rw [← mul_div_assoc,div_le_div_iff₀ (S.positive_r _ (h.ok _ e).1) r]
    linarith only [mul_le_mul_of_nonneg_left
      (within_band h.good.1 (h.ok _ e).1 (h.band _ e).symm) d.le]
  · intro p m q l
    have z := norm_sub_le_norm_sub_add_norm_sub (aim S p) (aim S p₀) (aim S q)
    rw [norm_sub_rev (aim S p₀)] at z
    linarith only [axis _ m,axis _ l,mul_le_mul_of_nonneg_left z pb.le]
  intro p m
  rcases mem_insert.mp m with rfl|e
  · exact extra
  exact ((h.more pb le).span _ e).enlarge (subset_insert ..)

end Route

end
end Voronoi.Paths
