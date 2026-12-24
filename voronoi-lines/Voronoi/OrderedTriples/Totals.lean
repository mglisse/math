import Voronoi.OrderedTriples.Counts

/-!
# Counting the list by the first two labels
-/

namespace Voronoi.OrderedTriples

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F : Type} {m t : ℕ} [Fintype A] [Fintype F] [AddCommGroup F] {p : Plan A F m}
variable {u v w : A × F} {c e : F × Fin m}

theorem total {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {d : ℕ} (T : Finset (X × Y × Z))
    (h : ∀ x y, (univ.filter fun z => (x,y,z) ∈ T).card = d) :
    T.card = d * (Fintype.card X * Fintype.card Y) := by
  calc
    T.card = (univ.filter fun q => q ∈ T).card := by simp
    _ = ∑ x, ∑ y, (univ.filter fun z => (x,y,z) ∈ T).card := by
      simp only [card_filter,Fintype.sum_prod_type]
    _ = d * (Fintype.card X * Fintype.card Y) := by
      simp only [h,sum_const,card_univ,smul_eq_mul]
      rw [← mul_assoc,mul_comm]

theorem length (p : Plan A F m) :
    (triples p).card = m * (Fintype.card A * Fintype.card F)^2 := by
  have h := total (d:=m) (triples p) (by
    intro x y
    convert uv_count p x y using 1
    congr 1
    ext
    simp)
  rw [h,Fintype.card_prod,sq]

end
end Voronoi.OrderedTriples
