import Voronoi.Links.Sheets

/-!
# A linear transfer from the shadow, subject to a light exception
-/

namespace Voronoi.Links

open Finset Filter Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors
open scoped Classical Topology
noncomputable section

variable {α : Type} [LinearOrder α] [Fintype α] {L : α → Site R3}
variable {M U F G : Finset (Finset α)} {S T W : Finset α}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α} {i j k l : α}
variable {n m d r s p h : ℕ} {f : ℕ → ℕ}

open Agreement

/-- A quartet is charged either to a light face or to a pair with
large station changes for the two other labels. -/
def Assigned (L : α → Site R3) (M F : Finset (Finset α)) (X : Finset α → R3) :=
  ∀ W ∈ M, (∃ T ∈ F, T ⊆ W) ∨ ∃ e ∈ two W, Ready L W e (X W)

theorem enough (h : Tested L M X c) (g : IsolatedAt L M X)
    (l : Fintype.card α ≤ n) (v : Envelope.Price f)
    (a : Light M F d) (x : Assigned L M F X) :
    M.card ≤ 9*(d+2*f n)*(triples M).card := by
  apply together a h.size (part L M X) _ (fun e _ => at_pair h g l v e)
  intro W w
  rcases x W w with ⟨T,m,u⟩|⟨e,m,u⟩
  · exact mem_union_left _ (mem_biUnion.mpr ⟨T,m,mem_filter.mpr ⟨w,u⟩⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_biUnion.mpr ⟨W,w,m⟩,
      mem_filter.mpr ⟨mem_occurrences.mpr ⟨w,m⟩,u⟩⟩)

theorem reduce (r : ℕ) :
    ∃ f, Bound r f ∧ ∀ n : ℕ, ∀ {α : Type} [LinearOrder α] [Fintype α],
    Fintype.card α ≤ n → ∀ (L : α → Site R3) M X c,
    Tested L M X c → IsolatedAt L M X →
    ∀ F d, Light M F d → Assigned L M F X →
      M.card ≤ 9*(d+f n)*(triples M).card := by
  obtain ⟨f,p,q⟩ := Envelope.count r
  exact ⟨_,(Bound.const 2).mul p,fun _ {_} [_] [_] l _ _ _ _ h g _ _ a x =>
    enough h g l q a x⟩

end
end Voronoi.Links
