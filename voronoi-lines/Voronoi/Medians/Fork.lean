import Voronoi.AngularCount.Early
import Voronoi.ContactOrder.Parts

/-!
# Two paths through a common pair of copies
-/

namespace Voronoi.Medians

open Finset Endpoint Timeline AngularCount
open scoped Classical
noncomputable section

variable {α γ : Type} {E V : Finset (γ × γ)} {L : γ → α} {M k n m : ℕ}
variable {s : Bool} {A B C D : γ × γ} {X : Fin n → α → ℝ}

/-- Multiplicity is measured at one vertex, after forgetting the copy
of its neighbor. -/
def Multiplicity (E : Finset (γ × γ)) (L : γ → α) (M : ℕ) :=
  ∀ s x y, (E.filter fun e => side s e = x ∧ L (side (!s) e) = y).card ≤ M

theorem Multiplicity.sub (h : Multiplicity E L M) (u : V ⊆ E) : Multiplicity V L M :=
  fun s x y => (card_le_card (filter_subset_filter _ u)).trans (h s x y)

theorem Multiplicity.single [Fintype γ] (h : Multiplicity E L M) (u : V ⊆ E)
    (s : Bool) (g : ∀ ⦃e⦄, e ∈ V → ∀ ⦃f⦄, f ∈ V → side s e = side s f →
      L (side (!s) e) = L (side (!s) f)) : Cheap V M := by
  refine ContactOrder.one_end s (fun x => ?_)
  rcases (V.filter fun e => side s e = x).eq_empty_or_nonempty with z|⟨e,he⟩
  · simp [z]
  apply le_trans _ (h s x (L (side (!s) e)))
  obtain ⟨v,t⟩ := mem_filter.mp he
  refine card_le_card (fun f hf => ?_)
  obtain ⟨w,r⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨u w,r,g w v (r.trans t.symm)⟩

/-- Edges `A, B` held in reserve for `C, D`, respectively, may use
the same physical first label. Only two inequalities between labels
on opposite sides of different edges will be needed later. -/
structure Fork (E : Finset (γ × γ)) (L : γ → α) (s : Bool) (X : Fin n → α → ℝ)
    (A B C D : γ × γ) : Prop where
  a : A ∈ E
  b : B ∈ E
  c : C ∈ E
  d : D ∈ E
  ac : side (!s) A = side (!s) C
  bd : side (!s) B = side (!s) D
  cd : side s C = side s D
  left : L (side s A) ≠ L (side s C)
  right : L (side s B) ≠ L (side s C)
  diff : L (side (!s) C) ≠ L (side (!s) D)
  ac_le : ∀ i, X i (L (side s A)) ≤ X i (L (side s C))
  bc_le : ∀ i, X i (L (side s B)) ≤ X i (L (side s C))
  cd_le : ∀ i, X i (L (side (!s) C)) ≤ X i (L (side (!s) D))

theorem Fork.restrict (h : Fork E L s X A B C D) (t : Fin m ↪o Fin n) :
    Fork E L s (X ∘ t) A B C D :=
  ⟨h.a,h.b,h.c,h.d,h.ac,h.bd,h.cd,h.left,h.right,h.diff,
    fun i => h.ac_le (t i),fun i => h.bc_le (t i),fun i => h.cd_le (t i)⟩

end
end Voronoi.Medians
