import Voronoi.Orders.Density
import Voronoi.Exponent.Evidence

/-!
# Graphs on ordered blocks of scalar keys
-/

namespace Voronoi.Orders

open Finset Timeline Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable [LinearOrder κ] {M N : Finset (Finset α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {E : Finset (α × α)} {T : Finset ι}
variable {r g : Finset α → ℕ} {φ : Finset α → ι} {z : Finset α → κ}
variable {b c X Y Z D m n k a : ℕ}

variable {q L : ℕ}

theorem scalar (size : (univ : Finset α).card ≤ 2^q)
    (test : ∀ a : Exponent.Count.Blocks κ b, Sparse univ (a.record (occurrences M) z) q L) :
    Limit univ (contract z (occurrences M)) b (density L) := by
  rintro E _ ⟨x,m,g⟩
  let a : Exponent.Count.Blocks κ b :=
    { piece := fun i => univ.image (x i)
      apart := by
        intro i j h t ht u hu
        obtain ⟨e,_,rfl⟩ := mem_image.mp ht
        obtain ⟨f,_,rfl⟩ := mem_image.mp hu
        exact g i j h e f }
  refine cheap (test a) size ?_
  intro e he i
  obtain ⟨k,hk,h⟩ := mem_image.mp (m i ⟨e,he⟩)
  exact ⟨k,hk,mem_image.mpr ⟨⟨e,he⟩,mem_univ _,h.symm⟩⟩

end
end Voronoi.Orders
