import Voronoi.Double.Steps
import Voronoi.Branches.Times

/-!
# Using an unordered step estimate on directed requests
-/

namespace Voronoi.Climb

open Finset Exponent Exponent.Count Timeline Branches
open scoped Classical
noncomputable section

variable {α β γ ι τ : Type} [LinearOrder α] [Fintype α] [LinearOrder τ]
variable {m D n : ℕ} {I : Finset ι} {E : Finset (α × α)}
variable {e : ι → α × α} {x y : ι → τ}

def sorted (a : α × α) := (min a.1 a.2, max a.1 a.2)

omit [Fintype α] in
theorem cases (a : α × α) : sorted a = a ∨ sorted a = a.swap := by
  rcases le_total a.1 a.2 with h|h
  · exact .inl (Prod.ext (min_eq_left h) (max_eq_right h))
  exact .inr (Prod.ext (min_eq_right h) (max_eq_left h))

theorem cheap (h : Cheap (E.image sorted) D) : Cheap E (2*D) := by
  let G := E.image sorted
  have v : E ⊆ G ∪ G.image Prod.swap := by
    intro a u
    have m : sorted a ∈ G := mem_image_of_mem _ u
    rcases cases a with r|r
    · exact mem_union_left _ (r ▸ m)
    exact mem_union_right _ (mem_image.mpr ⟨_,m,by rw [r,Prod.swap_swap]⟩)
  intro p
  let w (a : α × α) := min (p a.1) (p a.2)
  have eq : ∑ a ∈ G.image Prod.swap, w a = ∑ a ∈ G, w a := by
    rw [sum_image (by
      intro a _ b _ z
      simpa using congrArg Prod.swap z)]
    exact sum_congr rfl fun _ _ => min_comm .. 
  change (∑ a ∈ E, w a) ≤ _
  apply (sum_le_sum_of_subset v).trans
  apply (show (∑ a ∈ G ∪ G.image Prod.swap, w a) ≤
      (∑ a ∈ G, w a) + ∑ a ∈ G.image Prod.swap, w a from
    (Nat.le_add_right ..).trans_eq sum_union_inter).trans
  rw [eq,←two_mul,mul_assoc]
  exact Nat.mul_le_mul_left 2 (h p)

theorem directed {g : I → Finset α} {p q : I → γ} {w : γ → τ}
    (h : Steps g p q w m D)
    (low : ∀ i (a : i ∈ I), x i ≤ w (p ⟨i,a⟩))
    (high : ∀ i (a : i ∈ I), w (q ⟨i,a⟩) ≤ y i)
    (hit : ∀ i (a : i ∈ I), sorted (e i) ∈ two (g ⟨i,a⟩)) :
    Double.Separated I x y e m (2*D) := by
  intro E r mem same line
  apply cheap
  let G := E.image sorted
  have z (a : G) : ∃ t : E, sorted t.val = a.val := by
    obtain ⟨t,b,u⟩ := mem_image.mp a.property
    exact ⟨⟨t,b⟩,u⟩
  choose t u using z
  apply h _ (fun j a => ⟨r j (t a),mem j _⟩)
  · intro j a
    have b := hit _ (mem j (t a))
    simpa only [same j (t a),u a] using b
  intro i j l a b
  exact (high _ _).trans_lt ((line _ _ l (t a) (t b)).trans_le (low _ _))

end
end Voronoi.Climb
