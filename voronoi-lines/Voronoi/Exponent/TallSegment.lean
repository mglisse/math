import Voronoi.Exponent.TallHits

/-!
# The two-way conclusion on a vertical segment

Both witness lists are fixed before the choice of chord. No edge
classification by chord length is required in the original blocks.
-/

namespace Voronoi.Exponent.Tall

open Height Local Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type*} [Fintype α] [Fintype β]
variable {A : α → Site E} {B : β → Site E}
variable {i : α} {j : β} {X : E} {H K c ξ : ℝ} {u : Units E}
variable {n D : ℕ} {V : Finset ι} {l : ι → α} {m : ι → β}
variable {W Q R : Set E}

def Sparse (V : Finset ι) (l : ι → α) (m : ι → β) : Prop :=
  (∃ p : α ⊕ β → ℝ, Function.Injective p ∧ NoAlternation (Link V l m) Finset.univ p) ∨
    ∃ z ∈ V, (∀ x ∈ V, l x = l z → x = z) ∨ (∀ x ∈ V, m x = m z → x = z)

structure CutsAt (u : Units E) (A : α → Site E) (B : β → Site E)
    (V : Finset ι) (l : ι → α) (m : ι → β) (D : ℕ) : Prop where
  close : CloseCuts u.s (Sum.elim (u.site ∘ A) (u.site ∘ B)) Finset.univ (Link V l m) D
  sep : CutBound u.s (u.site ∘ A) (u.site ∘ B) V l m D

theorem Segment.sparse (s : Segment u X A B V l m W Q R K c)
    (seed : Frame E) (precision : Precision K c ξ n)
    (low : Low u X H K ξ) (key : Mark u.s.N X A B i j W Q R K c)
    (ws : Narrow W ξ) (qs : Narrow Q ξ) (rs : Narrow R ξ)
    (left : ∀ k, Data u.s.N (A k) u.base H K)
    (right : ∀ k, Data u.s.N (B k) u.base H K) (proper : Proper A B X)
    (cuts : CutsAt u A B V l m D)
    (many : D + (Fintype.card α + Fintype.card β)^2 < n)
    (ne : V.Nonempty) (simple : ∀ x ∈ V, ∀ y ∈ V, l x = l y → m x = m y → x = y) :
    Sparse V l m := by
  have t := s.base low key ws qs rs left right proper
  obtain ⟨J,μ,σ,γ,a,bj,len,b,coarse,sm,sep,L,η,δ,w,bd,len',d,fine,small⟩ := precision
  rcases le_total ‖axis u.s.N X (A i)-axis u.s.N X (B j)‖ γ with close|far
  · have ⟨_,_,_,_,choice⟩ := b
    exact .inl (t.order seed bj len b close coarse
      (s.wins low key.center ws sm choice.list.pos choice.list.unit) cuts.close many)
  · have ⟨_,_,_,_,_,_,choice⟩ := d
    refine .inr (t.leaf seed bd len' d far sep fine
      (s.wins low key.center ws small choice.list.pos choice.list.unit) cuts.sep ?_ ne simple)
    exact lt_of_le_of_lt (Nat.add_le_add_left
      (by linarith only [Nat.zero_le (Fintype.card α * Fintype.card β)]) _) many

end Voronoi.Exponent.Tall
