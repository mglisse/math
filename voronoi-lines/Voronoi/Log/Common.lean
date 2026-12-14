import Voronoi.Exponent.SeriesCodes
import Voronoi.Log.Panels

/-!
# Coding on every pair in the class before restricting to a bounded graph
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Nearest
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {f : Finset S.label → ℝ} {K : ℝ} {l : ℕ}

namespace Common

def Picks (A : Series S f n K) (attr : Finset S.label → S.label → S.label → γ)
    (c : γ) (W : S.label → S.label → Prop) : Prop :=
  ∀ ⦃x y⦄, W x y → ∀ t, ∃ i ∈ A.part t, S.Hit i x y ∧ attr i x y = c

theorem choices {A : Series S f n K} {attr : Finset S.label → S.label → S.label → γ}
    {c : γ} {W : S.label → S.label → Prop} (p : Picks A attr c W)
    {G : TestGraph S q} (w : ∀ e, W (G.x e) (G.y e)) :
    ∃ z : Series.Choices A G attr, ∀ t e, attr (z.take t e) (G.x e) (G.y e) = c := by
  choose i m h a using fun t e => p (w e) t
  exact ⟨⟨i,m,h,fun t e v f => (a t e).trans (a v f).symm⟩,a⟩

theorem coded [Fintype γ] (A : Series S f b K)
    (attr : Finset S.label → S.label → S.label → γ)
    {F : S.label → S.label → Prop}
    (many : Fintype.card γ*n < b)
    (test : ∀ (B : Series S f (n+1) K) (c : γ) (W : S.label → S.label → Prop)
      (r s : Fin (S.k+2)), RoleGraph S W r s → (∀ ⦃x y⦄, W x y → F x y) →
        Picks B attr c W → Sparse univ W q l) :
    Sparse univ (fun x y => F x y ∧ A.record x y) q (16*(Fintype.card γ^b * l)) := by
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
  exact test (A.select u) c _ r s ⟨diff,fun _ _ h => ⟨h.1.1,h.1.2.1⟩⟩
    (fun _ _ e => e.1.2.2.1) (fun _ _ e => e.2)

end Common

end Voronoi.Log
