import Voronoi.Paths.Turn

/-!
# A local comparison that only uses the two marks
-/

namespace Voronoi.Paths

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

theorem Route.answer (h : Route S C₀ p₀ b δ) (s : Setup c ε η J)
    (cap : Common S c) (small : 2*δ ≤ η) (pb : 0 < b) (pt : 0 < T)
    (size : S.d p₀.1 = T*b)
    (l : Aspect.AtMark S (dir S p₀) (32*b) c p₀.1)
    (m : (i,x) ∈ C₀)
    (along : ∀ u ∈ i, ∃ q ∈ C₀, ‖(S.L u).u-dir S q‖ ≤ 8*b) :
    ∃ U, ‖U‖ = 1 ∧ ∀ V, ‖U-V‖ ≤ c →
      Answer S c ε J b (T/2) (S.d p₀.1) i x V := by
  obtain ⟨U,charge⟩ := h.force s cap small pb pt size l m
  refine ⟨U,charge.unit,?_⟩
  intro V hv j mj y my u hu span t Z n
  let C := insert (j,y) C₀
  have far : Span S C b (9*(ε/100*S.d p₀.1)) (S.Q i x) (S.Q j y) := by
    refine Span.change span pb ?_
    intro p hp
    rcases mem_insert.mp hp with rfl|e
    · exact ⟨_,mem_insert_of_mem m,by rw [sub_self,norm_zero]; positivity⟩
    rcases mem_insert.mp e with rfl|e
    · obtain ⟨q,g,z⟩ := along _ hu
      exact ⟨q,mem_insert_of_mem g,z⟩
    rw [mem_singleton.mp e]
    exact ⟨_,mem_insert_self ..,by rw [sub_self,norm_zero]; positivity⟩
  have d := S.positive_d _ h.good.1
  have more : Span S C b (ε*S.d p₀.1) (loc S p₀) (loc S (j,y)) := by
    refine (((h.span _ m).enlarge (subset_insert ..)).add far).more pb ?_
    linarith only [mul_le_mul_of_nonneg_right small d.le,
      mul_le_mul_of_nonneg_right s.mesh d.le,mul_pos s.pe d]
  obtain ⟨a,g⟩ := charge.apply (j,y) ⟨mj,my⟩ more t
  rw [show 2*(T/2) = T by ring] at n
  exact replace s (S.positive_r _ (h.ok _ m).1) charge.unit hv a g n

end
end Voronoi.Paths
