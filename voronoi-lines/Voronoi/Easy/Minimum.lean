import Voronoi.Easy.Close

/-!
# Assigning quartets to a shortest pair
-/

namespace Voronoi.Easy

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors Links
open scoped Classical
noncomputable section

variable {α : Type} {L : α → Site R3} {S T W : Finset α} {i j k l : α}
variable {Y : R3} {d h : ℝ} {a b x y : Site R3}
variable [LinearOrder α] [Fintype α] {M F G : Finset (Finset α)}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α}
variable {n m r s p D : ℕ} {f : ℕ → ℕ}

omit [Fintype α]
section

theorem shortest (l : 1 < W.card) (L : α → Site R3) (Y : R3) :
    ∃ e ∈ two W, Few L W Y e.1 e.2 := by
  obtain ⟨i,u,j,v,h⟩ := one_lt_card.mp l
  have n : (two W).Nonempty := by
    rcases h.lt_or_gt with t|t
    · exact ⟨(i,j),mem_two.mpr ⟨u,v,t⟩⟩
    · exact ⟨(j,i),mem_two.mpr ⟨v,u,t⟩⟩
  obtain ⟨e,m,q⟩ := (two W).exists_min_image (fun e => chord L Y e.1 e.2) n
  refine ⟨e,m,?_⟩
  intro x a y b ne
  rcases ne.lt_or_gt with t|t
  · exact q (x,y) (mem_two.mpr ⟨a,b,t⟩)
  · rw [symmetry L Y x y]
    exact q (y,x) (mem_two.mpr ⟨b,a,t⟩)

theorem assigned (g : ∀ W ∈ M, W.card = 4) (L : α → Site R3) (X : Finset α → R3) :
    Assigned L M (good L M X) X := by
  intro W w
  obtain ⟨e,m,p⟩ := shortest (W:=W) (by rw [g W w]; decide) L (X W)
  by_cases q : Ready L W e (X W)
  · exact .inr ⟨e,m,q⟩
  exact .inl (failure w m p q)

end

end
end Voronoi.Easy
