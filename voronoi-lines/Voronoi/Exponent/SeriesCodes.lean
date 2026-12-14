import Voronoi.Exponent.SeriesWindows

/-!
# Common attributes on a whole test graph

The stored attribute can include properties of the winning labels
and of the query. Record a vector of attributes before extracting
a common subsequence. Only after this operation is a bounded test
graph proposed.
-/

namespace Voronoi.Exponent.Nearest.Series

open Finset Count
open scoped Classical

variable {χ : Option ℕ}
variable {E γ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {f : Finset S.label → ℝ} {K : ℝ} {b n q : ℕ}

structure Choices (A : Series S f n K) (G : TestGraph S q)
    (attr : Finset S.label → S.label → S.label → γ) where
  take : Fin n → G.edge → Finset S.label
  inside : ∀ t e, take t e ∈ A.part t
  hit : ∀ t e, S.Hit (take t e) (G.x e) (G.y e)
  same : ∀ t e u y, attr (take t e) (G.x e) (G.y e) =
    attr (take u y) (G.x y) (G.y y)

def price (γ : Type) [Fintype γ] (b : ℕ) := 16*(Fintype.card γ^b * 1)

theorem coded [Fintype γ] (A : Series S f b K)
    (attr : Finset S.label → S.label → S.label → γ)
    {F : S.label → S.label → Prop}
    (many : Fintype.card γ*n < b)
    (test : ∀ (B : Series S f (n+1) K) (G : TestGraph S q),
      (∀ e, F (G.x e) (G.y e)) → Choices B G attr → G.Outcome) :
    Sparse univ (fun x y => F x y ∧ A.record x y) q (price γ b) := by
  refine Sample.by_roles (S:=S) ?_ ?_
  · intro x y g
    obtain ⟨i,_,h⟩ := g.2 ⟨0,Nat.zero_lt_of_lt many⟩
    exact h.ne_color
  intro r s diff
  let P (c : γ) (t : Fin b) (x y : S.label) :=
    ∃ i ∈ A.part t, S.Hit i x y ∧ attr i x y = c
  refine Sparse.steps P many ?_ ?_
  · intro x y g t
    obtain ⟨i,hi,w⟩ := g.2.2.2 t
    exact ⟨_,i,hi,w,rfl⟩
  intro c u
  refine TestGraph.sparse diff (fun _ _ h => ⟨h.1.1,h.1.2.1⟩) ?_
  intro G h
  have picks (t) (e) := (h e).2 t
  unfold P at picks
  choose i m p a using picks
  exact test (A.select u) G (fun e => (h e).1.2.2.1)
    ⟨i,m,p,fun t e v w => (a t e).trans (a v w).symm⟩

end Voronoi.Exponent.Nearest.Series
