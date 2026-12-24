import Voronoi.Spans.Bills
import Voronoi.Repetition.Growth

/-!
# Passing from disjoint blocks of visits to a graph test on times
-/

namespace Voronoi.Spans

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable {a : ι → ι} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {B : α × α → Finset ι} {C D K L n m b h k : ℕ}

variable {z : ι → Finset α → β} {c : β} {H : α × α → Finset ι}

open Timeline
variable {E : Finset (α × α)}

def Outer (g : ι → Finset α) (a : ι → ι) (b D : ℕ) :=
  ∀ E : Finset (α × α), ∀ r : Fin b → E → ι,
    (∀ i e, e.val ∈ two (g (r i e))) →
    (∀ i j, i < j → ∀ e f, r i e < a (r j f)) → Cheap E D

omit [Fintype ι] in
/-- An unused block supplies a preceding visit on the later pair.
The whole later interval must come after that visit. -/
theorem Visits.limit (v : Visits g a B) (o : Outer g a b D) :
    Limit univ B (2*b) D := by
  rintro E _ ⟨r,m,p⟩
  let s (i : Fin b) : Fin (2*b) := ⟨2*i.val,by omega⟩
  let u (i : Fin b) : Fin (2*b) := ⟨2*i.val+1,by omega⟩
  refine o E (fun i => r (s i)) (fun _ _ => v.actual (m _ _)) ?_
  intro i j h e d
  have l : s i < u i := by simp [s,u]
  have z : u i < s j := by simp [s,u]; omega
  exact (p _ _ l e d).trans (v.apart d.val (m _ _) (m _ _) (p _ _ z d d))

theorem Visits.budget (v : Visits g a B) (o : Outer g a b D) (sm : Fintype.card ι ≤ 2^h) :
    Rounding.Budget B ((Short.price (2*b) h + 1)*(support (univ.image g)).card)
      (Short.price (2*b) h * D) := by
  intro A P u s
  let E := support (univ.image g)
  have eq : mass univ A = mass E A := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro e _ n
    by_contra no
    obtain ⟨t,m⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
    exact n (mem_biUnion.mpr ⟨g t,mem_image_of_mem _ (mem_univ t),v.actual (u e m)⟩)
  rw [eq]
  have z := Short.valid (2*b) h (E:=E) (T:=(univ : Finset ι)) (A:=A) (P:=P)
    (by simpa using sm) (fun _ _ => subset_univ _) (fun _ => subset_univ _)
    ((v.limit o).sub (subset_univ _) (fun e _ => u e)) (fun _ _ => s _ (mem_univ _))
  exact z.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)

end
end Voronoi.Spans
