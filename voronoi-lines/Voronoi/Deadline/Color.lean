import Voronoi.Deadline.Singles
import Voronoi.Tickets.Three

/-!
# Using the within-color hypothesis
-/

namespace Voronoi.Deadline

open Finset Timeline Endpoint Joint Menu Tickets Lookup
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable {F : Bool → Family u α β}

def ByColor (F : Bool → Family u α β) (color : ι → κ) (M D : ℕ) :=
  ∀ I : Finset ι, I.card ≤ (M + (I.image (badge F color false)).card +
    (I.image (badge F color true)).card) * D

variable [Fintype ι]

theorem by_color {a : Trio ι γ} (g : a.Local univ color D)
    (keys : units univ a.short color ≤ M)
    (long : ∀ c i j, (F c).row i = (F c).row j → a.long c i = a.long c j) :
    ByColor F color M D := by
  intro I
  have get (c) : units I (a.long c) color ≤ (I.image (badge F color c)).card := by
    refine Knows.card ?_
    intro i _ j _ e
    exact Prod.ext (long c i j (congrArg (fun y => y.1.2) e)) (congrArg (fun y : (Bool × β) × κ => y.2) e)
  exact (g.sub (subset_univ I)).count.trans (Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.add_le_add ((units_sub (subset_univ I) _ _).trans keys)
      (get false)) (get true)))

variable {I : Finset ι}

theorem paid (z : Tables F color M L) (g : ByColor F color M D)
    (h : ∀ i ∈ I, Both z i) : I.card ≤ (M + L*M + L*M) * D := by
  have m (a) : (I.image (badge F color a)).card ≤ L*M :=
    (card_le_card (image_subset_iff.mpr (fun i mi => h i mi a))).trans z.stored
  exact (g I).trans (Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.add_le_add_left (m false) _) (m true)))

end
end Voronoi.Deadline
