import Voronoi.Departure.Moving

/-!
# Counting by a common sublist of observations
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

def Counts (G : ι → ι → Prop) (q : ℕ) :=
  ∀ E : Finset (ι × ι), (∀ e ∈ E, G e.1 e.2) → E.card ≤ q

def lists (n m : ℕ) := Fintype.card (Fin m ↪o Fin n)

namespace Counts

theorem sub (h : Counts G q) (s : ∀ ⦃i j⦄, F i j → G i j) : Counts F q :=
  fun _ a => h _ fun e w => s (a e w)

theorem swap (h : Counts G q) : Counts (fun i j => G j i) q := by
  intro E sub
  rw [← card_image_of_injective E (@Prod.swap_injective ι ι)]
  apply h
  intro e m
  obtain ⟨a,u,rfl⟩ := mem_image.mp m
  exact sub a u

theorem add (h : Counts G q) (r : Counts F k) :
    Counts (fun i j => G i j ∨ F i j) (q+k) := by
  intro E sub
  let L := E.filter (fun e => G e.1 e.2)
  let R := E.filter (fun e => F e.1 e.2)
  have w : E ⊆ L ∪ R := by
    intro e me
    exact mem_union.mpr ((sub e me).imp (fun s => mem_filter.mpr ⟨me,s⟩)
      (fun s => mem_filter.mpr ⟨me,s⟩))
  exact (card_le_card w).trans ((card_union_le _ _).trans
    (Nat.add_le_add (h L fun _ s => (mem_filter.mp s).2) (r R fun _ s => (mem_filter.mp s).2)))

theorem family {α : Type} [Fintype α] {R : α → ι → ι → Prop}
    (h : ∀ a, Counts (R a) q) :
    Counts (fun i j => ∃ a, R a i j) (Fintype.card α*q) := by
  intro E sub
  let L := fun a => E.filter (fun e => R a e.1 e.2)
  have w : E ⊆ univ.biUnion L := by
    intro e me
    obtain ⟨a,s⟩ := sub e me
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨me,s⟩⟩
  rw [← card_univ]
  exact (card_le_card w).trans (Storage.union_card_le _ L fun a _ =>
    h a _ fun _ s => (mem_filter.mp s).2)
end Counts

theorem always {P : Fin n → Prop} (p : ∀ k, P k) : Usually q P := by
  simp [Usually,p]

end
end Voronoi.Departure
