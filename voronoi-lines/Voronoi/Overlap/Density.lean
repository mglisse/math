import Voronoi.Overlap.ThreeEdges

/-!
# Counting one class of edges with common comparisons
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : ι → Measure β h}
variable {P : ι → α → α → Prop} {u : ι → Group h}

/-- The two vertex classes are counted separately even when both
take values in the same ambient type. -/
def mass (E : Finset α) (v w : α → β) := (E.image v).card + (E.image w).card

def Thin (v w : α → β) (E : Finset α) (r : ℕ) := E.card ≤ r * mass E v w

theorem mass_mono (v w : α → β) (s : S ⊆ E) : mass S v w ≤ mass E v w :=
  Nat.add_le_add (card_le_card (image_mono _ s)) (card_le_card (image_mono _ s))

theorem Thin.flip (a : Thin v w E r) : Thin w v E r := by
  unfold Thin mass at *
  rwa [add_comm]

theorem Thin.mono (a : Thin v w E r) (s : r ≤ t) : Thin v w E t :=
  le_trans a (Nat.mul_le_mul_right _ s)

theorem Thin.cover {L : Finset γ} (F : γ → Finset α)
    (sub : ∀ i ∈ L, F i ⊆ E) (all : ∀ e ∈ E, ∃ i ∈ L, e ∈ F i)
    (thin : ∀ i ∈ L, Thin v w (F i) r) : Thin v w E (L.card*r) := by
  have reach : E ⊆ L.biUnion F := fun _ h => mem_biUnion.mpr (all _ h)
  refine (card_le_card reach).trans ((Storage.union_card_le L F (B:=r*mass E v w) ?_).trans
    (by rw [mul_assoc]))
  exact fun i hi => (thin i hi).trans (Nat.mul_le_mul_left _ (mass_mono _ _ (sub i hi)))

theorem Thin.of_charged (a : Charged E v w r) : Thin v w E r := by
  obtain ⟨L,R,cl,cr,all⟩ := a
  have sub : E ⊆ ((E.image v).biUnion L) ∪ ((E.image w).biUnion R) := by
    intro e he
    rcases all e he with l|u
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_image_of_mem _ he,l⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_image_of_mem _ he,u⟩)
  unfold Thin mass
  rw [mul_comm,add_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (Storage.union_card_le _ _ (fun i _ => cl i)) (Storage.union_card_le _ _ (fun i _ => cr i))))

def basic (b : ℕ) := 2^b * 2

theorem Probes.within (p : Probes M P v w E W k) (s : SimplePair v w E)
    (big : k < W.card) (through : ∀ e ∈ E, ∀ i ∈ W,
      ((M i).L (v e)).within ((M i).R (w e))) : Thin v w E 1 := by
  apply Thin.of_charged
  refine ⟨star E v,fun _ => ∅,?_,by simp,fun _ h => Or.inl (mem_filter.mpr ⟨h,rfl⟩)⟩
  intro i
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨me,eq⟩ := mem_filter.mp he
  obtain ⟨mf,eq'⟩ := mem_filter.mp hf
  exact p.same s big through me mf (eq.trans eq'.symm)

theorem Probes.uniform [Fintype ι] (p : Probes M P v w E W k) (s : SimplePair v w E)
    (t : Tournament P) (size : 2*k < W.card)
    (cl : ∀ e ∈ E, ∀ i ∈ W, Classified (M i) (v e) (w e) (u i)) :
    Thin v w E (basic (Fintype.card ι)) := by
  let R (y : β) := (star E w y).filter
    (fun e => ¬ ∃ U ⊆ W, k < U.card ∧ Earlier P w E e U)
  let B (y : β) (U : Finset ι) := (star E v y).filter (fun e => Earlier P w E e U)
  let L : Finset (Finset ι) := W.powerset.filter (fun U => k < U.card)
  apply Thin.of_charged
  refine ⟨fun y => L.biUnion (B y),R,?_,?_,?_⟩
  · intro y
    have r : L.card ≤ 2^Fintype.card ι := (card_le_univ _).trans (by simp)
    refine (Storage.union_card_le L (B y) (B:=2) ?_).trans (Nat.mul_le_mul_right _ r)
    intro U l
    exact p.two s (mem_powerset.mp (mem_filter.mp l).1) (mem_filter.mp l).2 cl y
  · intro y
    exact (exceptions t size w E y).trans (by unfold basic; exact Nat.succ_le_of_lt (by positivity))
  · intro e me
    by_cases q : ∃ U ⊆ W, k < U.card ∧ Earlier P w E e U
    · obtain ⟨U,sub,bd,c⟩ := q
      exact .inl (mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨mem_powerset.mpr sub,bd⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨me,rfl⟩,c⟩⟩)
    exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨me,rfl⟩,q⟩)

end
end Voronoi.Log.Cut.Overlap
