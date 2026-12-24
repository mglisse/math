import Voronoi.Medians.Select

/-!
# Weighted cost of excluding two ordered paths
-/

namespace Voronoi.Medians

open Finset Endpoint Timeline AngularCount
open scoped Classical
noncomputable section

variable {α γ : Type} {E V : Finset (γ × γ)} {L : γ → α} {M k n m : ℕ}
variable {s : Bool} {A B C D : γ × γ} {X : Fin n → α → ℝ}

open Reach

variable [Fintype γ]

def Steps (k : ℕ) := 2*(2*k+1)+1

theorem single (h : AffineOrder X) (p : Multiplicity E L M) (b : 2*k+1 ≤ n)
    (u : V ⊆ E) (r : ∀ C ∈ V, Reserve E L s X C)
    (test : ∀ (t : Fin k ↪o Fin n) ⦃A B C D⦄, Fork E L s (X ∘ t) A B C D → False) :
    Cheap V M := by
  refine p.single u s ?_
  intro C v D w g
  by_contra z
  rcases halves h b (L (side (!s) C)) (L (side (!s) D)) with ⟨d,a⟩|⟨d,a⟩
  · obtain ⟨_,_,f⟩ := fork (u v) (u w) (r C v) (r D w) g z (half b d) a
    exact test _ f
  · obtain ⟨_,_,f⟩ := fork (u w) (u v) (r D w) (r C v) g.symm (Ne.symm z) (half b d) a
    exact test _ f

theorem bound (h : AffineOrder X) (p : Multiplicity E L M) (b : Steps k ≤ n)
    (test : ∀ (t : Fin k ↪o Fin n) ⦃A B C D⦄, Fork E L s (X ∘ t) A B C D → False) :
    Cheap E (M+(M+M)) := by
  have large : 2*(2*k+1)+1 ≤ n := b
  let R (d : Bool) (C : γ × γ) := Reserve E L s (X ∘ half large d) C
  have pay (d : Bool) (V) (u : V ⊆ E) (r : ∀ C ∈ V, R d C) : Cheap V M :=
    single (h.restrict _) p le_rfl u r (fun t _ _ _ _ f => test (t.trans _) f)
  refine ContactOrder.two_parts (fun C => ¬∃ d, R d C) ?_ ?_
  · intro V u r
    refine p.single u (!s) ?_
    intro C v D w g
    rw [Bool.not_not]
    by_contra z
    exact (reserve h large (u v) (u w) g z).elim (r C v) (r D w)
  · intro V u r
    refine ContactOrder.two_parts (R false) (fun _ z => pay false _ (z.trans u)) ?_
    intro V' z y
    refine pay true _ (z.trans u) ?_
    intro C v
    obtain ⟨d,e⟩ := not_not.mp (r C (z v))
    cases d with
    | false => exact (y C v e).elim
    | true => exact e

end
end Voronoi.Medians
