import Voronoi.SpotLists.Layout

/-!
# Equal times give the same contact even for different pairs
-/

namespace Voronoi.SpotLists

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors Orders.Space Spots Tickets CellLists
open scoped Classical
noncomputable section

variable {d n m b h L J k q D F B C N : ℕ} {S : Sample R3 (some d)}
variable {ι : Type} {K G ε : ℝ} {a : Bool} {i j : Finset S.label} {u : ι → R3}
variable {I I₁ : Finset (Finset S.label)} {A : Finset R3} {f : Anchors.Grid A}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {l : Layout A I (feet S) ε F}
variable {e : Finset S.label → S.label × S.label} {t : Finset S.label → ι}

variable [LinearOrder ι]

theorem rank (z : Uses A l.rank) (sub : ∀ i ∈ I, feet S i ⊆ A)
    (j : I₁ ⊆ I) (c : Clock I₁ l.right t) :
    ∃ u : ι → R3, (∀ a, u a ∈ A) ∧ StrictMono (l.rank ∘ u) ∧
      ∀ i ∈ I₁, u (t i) ∈ feet S i := by
  obtain ⟨f,s,a,b,y⟩ := z
  obtain ⟨r,m,g,o⟩ := c.read
  choose v h w using fun x => l.endpt (r x) (j (m x))
  have p : ∀ x, v x ∈ A := fun x => sub _ (j (m _)) (h x)
  refine ⟨v,p,?_,?_⟩
  · have eq : l.rank ∘ v = l.right ∘ r := funext fun _ => (w _).symm
    rwa [eq]
  intro i hi
  obtain ⟨x,n,e⟩ := l.endpt i (j hi)
  have l₀ := sub i (j hi) n
  have v₀ : v (t i) = x := by
    refine (Spots.parts f a b).first (p _) l₀ ((y.ties _ (p _) _ l₀).mp ?_)
    exact (w _).symm.trans (((c.eq (m (t i)) hi).mp (g _)).trans e)
  rwa [v₀]

end
end Voronoi.SpotLists
