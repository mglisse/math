import Voronoi.CellLists.Data

/-!
# Moving between a traversal and the occupied times
-/

namespace Voronoi.CellLists

open Finset Timeline Tickets Branches Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {x y : ι → τ} {w w' : γ → τ}
variable {b n C D K L h m N F : ℕ}

variable [LinearOrder τ] [LinearOrder ν] {t : ι → ν}

namespace Clock
variable (c : Clock I x t)
include c

theorem lt (hi : i ∈ I) (hj : j ∈ I) : t i < t j ↔ x i < x j := by
  rw [← not_le,← not_le,c.order j hj i hi]

theorem eq (hi : i ∈ I) (hj : j ∈ I) : t i = t j ↔ x i = x j := by
  rw [le_antisymm_iff,le_antisymm_iff,c.order i hi j hj,c.order j hj i hi]

theorem size [Fintype ν] : Fintype.card ν ≤ I.card := by
  have h : univ ⊆ I.image t := fun a _ => mem_image.mpr (c.onto a)
  exact card_univ.symm.le.trans ((card_le_card h).trans card_image_le)

theorem read :
    ∃ r : ν → ι, (∀ a, r a ∈ I) ∧ (∀ a, t (r a) = a) ∧ StrictMono (x ∘ r) := by
  choose r u v using c.onto
  refine ⟨r,u,v,?_⟩
  intro i j h
  exact (c.lt (u i) (u j)).mp (by rwa [v,v])

end Clock

theorem canonical {t : ι → ↥(I.image x)} (v : ∀ i ∈ I, (t i).val = x i) :
    Clock I x t := by
  constructor
  · intro a
    obtain ⟨i,m,h⟩ := mem_image.mp a.property
    exact ⟨i,m,Subtype.ext ((v i m).trans h)⟩
  intro i m j n
  change (t i).val ≤ (t j).val ↔ _
  rw [v i m,v j n]

end
end Voronoi.CellLists
