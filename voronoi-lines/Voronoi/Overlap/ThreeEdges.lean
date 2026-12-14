import Voronoi.Overlap.Probes

/-!
# Six fixed edges give five in the required order
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : ι → Measure β h}
variable {P : ι → α → α → Prop} {u : ι → Group h}

/-- Six candidate edges are specified before the order on the
chosen layer is known. Only five enter the final contradiction. -/
theorem Probes.two (p : Probes M P v w E W k) (s : SimplePair v w E) (l : U ⊆ W)
    (big : k < U.card)
    (cl : ∀ e ∈ E, ∀ i ∈ W, Classified (M i) (v e) (w e) (u i))
    (y : β) : ((star E v y).filter (fun e => Earlier P w E e U)).card ≤ 2 := by
  by_contra! high
  obtain ⟨e,f,g,me,mf,mg,ef,eg,fg⟩ := two_lt_card_iff.mp high
  let A : Finset α := {e,f,g}
  have sub : A ⊆ (star E v y).filter (fun e => Earlier P w E e U) :=
    insert_subset me (insert_subset mf (singleton_subset_iff.mpr mg))
  have ok (x) (hx : x ∈ A) := mem_filter.mp (sub hx)
  have st (x) (hx : x ∈ A) := mem_filter.mp (ok x hx).1
  choose! r hr wr cr using (fun x (hx : x ∈ A) => (ok x hx).2)
  let D := A ∪ A.image r
  have ds : D ⊆ E := union_subset (fun x hx => (st x hx).1) (image_subset_iff.mpr hr)
  have bd : D.card ≤ 6 := by
    have d : A.card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
    exact (card_union_le _ _).trans (Nat.add_le_add d (card_image_le.trans d))
  obtain ⟨i,m,T,z,d,j⟩ := p _ ds bd _ l big
  have en : ∀ x ∈ A, x ∈ D := fun _ h => mem_union_left _ h
  have rn : ∀ x ∈ A, r x ∈ D := fun _ h => mem_union_right _ (mem_image_of_mem _ h)
  have inj (a b) (ha : a ∈ A) (hb : b ∈ A) (ne : a ≠ b) : z a ≠ z b :=
    fun h => ne (d.inj (en a ha) (en b hb) h)
  obtain ⟨a,b,c,ha,hb,hc,ab,bc⟩ := sort_three z
    (inj e f (by simp [A]) (by simp [A]) ef)
    (inj e g (by simp [A]) (by simp [A]) eg)
    (inj f g (by simp [A]) (by simp [A]) fg)
  have prior (x) (h : x ∈ A) : z (r x) < z x :=
    j _ (rn x h) _ (en x h) (cr x h i m)
  exact d.impossible (restricted s ds) (fun x hx => cl _ (ds hx) i (l m))
    (en a ha) (en b hb) (en c hc) (rn b hb) (rn c hc)
    ((st a ha).2.trans (st b hb).2.symm) ((st b hb).2.trans (st c hc).2.symm)
    (wr b hb) (wr c hc) ab bc (prior _ hb) (prior _ hc)

/-- Except for at most one edge per second endpoint, a first
comparison holds on more layers than any fixed six-edge test loses. -/
theorem exceptions (t : Tournament P) (size : 2*k < W.card)
    (w : α → β) (E : Finset α) (y : β) :
    ((star E w y).filter (fun e => ¬ ∃ U ⊆ W, k < U.card ∧ Earlier P w E e U)).card ≤ 1 := by
  rw [card_le_one]
  intro e me f mf
  obtain ⟨a,b⟩ := mem_filter.mp me
  obtain ⟨c,d⟩ := mem_filter.mp mf
  obtain ⟨he,ve⟩ := mem_filter.mp a
  obtain ⟨hf,vf⟩ := mem_filter.mp c
  by_contra ne
  by_cases q : k < (W.filter (fun i => P i e f)).card
  · exact d ⟨_,filter_subset _ _,q,e,he,ve.trans vf.symm,fun _ m => (mem_filter.mp m).2⟩
  have r := card_filter_add_card_filter_not (s:=W) (fun i => P i e f)
  refine b ⟨W.filter fun i => ¬ P i e f,filter_subset _ _,by omega,f,hf,vf.trans ve.symm,?_⟩
  exact fun _ m => t.flip _ ne (mem_filter.mp m).2

end
end Voronoi.Log.Cut.Overlap
