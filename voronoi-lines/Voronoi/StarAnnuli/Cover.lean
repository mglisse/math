import Voronoi.StarAnnuli.Ranges

/-!
# A constant size reduction from monotone turns to separated annuli
-/

namespace Voronoi.StarAnnuli

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {n m b J D : ℕ} {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a : Bool} {i j : Fin n} {K : ℝ} {w : Fin n → Z → ℝ}

open Compression
open Log.Cut.Overlap (Thin)

theorem cover (b : ℕ) (g : 1 ≤ K) :
    ∃ m C : ℕ, 0 < m ∧ ∀ {Z β : Type} {E : Finset Z} {V : Bool → Z → β}
      {n J : ℕ} {w : Fin n → Z → ℝ}, Falls V E w → m ≤ n →
      (∀ F ⊆ E, ∀ (l k : Fin n) (f : Fin b → Fin n),
        (∀ e ∈ F, Ranges w V F e K l k f) → ThinAt V F J) → ThinAt V E (C*J) := by
  obtain ⟨D,s⟩ := packing ℝ (4*K)
  let m := Breadth.amount D b
  let L : Finset (Pattern m b) := univ
  have pm : 1 < m := Breadth.many D b
  refine ⟨4*m,L.card,by omega,?_⟩
  intro Z β E V n J w h p test
  let F (c : Pattern m b) :=
    E.filter fun e => Ranges w V E e K (first p c.1) (last p c.1) (first p ∘ c.2)
  apply Thin.cover (L:=L) F (fun _ _ => filter_subset _ _)
  · intro e t
    obtain ⟨c,l⟩ := select h t p g s
    exact ⟨c,mem_univ _,mem_filter.mpr ⟨t,l⟩⟩
  intro c _
  exact test (F c) (filter_subset _ _) _ _ _ fun _ t =>
    (mem_filter.mp t).2.sub (filter_subset _ _)

end
end Voronoi.StarAnnuli
