import Voronoi.Spans.Records

/-!
# Recovering labels from an interval start or a set of stored points
-/

namespace Voronoi.Spans

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable {a : ι → ι} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {B : α × α → Finset ι} {C D K L n m b h k : ℕ}

variable (f : Flow B C D)
variable {H : α × α → Finset ι} {R : Finset (ι × Finset α)}

/-- Records for subsets whose every pair is represented by a point.
Only one record in the interval is needed for each such subset. -/
def Supplies (g : ι → Finset α) (a : ι → ι) (H : α × α → Finset ι)
    (R : Finset (ι × Finset α)) : Prop :=
  ∀ ⦃i S⦄, S ⊆ g i → 2 ≤ S.card → (∀ e ∈ two S, Meets a (H e) i) →
    ∃ t, (t,S) ∈ R ∧ a i ≤ t ∧ t ≤ i

def book (R : Finset (ι × Finset α)) :=
  R ∪ f.copies.image (fun d => (d.1,({d.2.1,d.2.2} : Finset α)))

theorem book_size (R : Finset (ι × Finset α)) :
    (book f R).card ≤ R.card + 4*C :=
  (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans f.copies_size) _)

omit [Fintype α] [LinearOrder ι] [Fintype ι] in
theorem add_head {out : α → Finset α}
    (m : S.erase y ∈ Storage.generate out T k)
    (l : x ∈ S) (r : y ∈ S) (ne : x ≠ y) (h : y ∈ out x) :
    S ∈ Storage.generate out T (k+1) := by
  apply mem_biUnion.mpr
  exact ⟨S.erase y,m,mem_image.mpr ⟨y,mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨ne,l⟩,h⟩,
    insert_erase r⟩⟩

/-- In the first alternative the time of the record belongs to the
mark interval. In the second it is the start of one of its arcs. -/
def Readable (a : ι → ι) (i : ι) (S : Finset α) (R : Finset (ι × Finset α)) :=
  ∃ t T, (t,T) ∈ book f R ∧ 2 ≤ T.card ∧ T.card ≤ S.card ∧
    S ∈ Storage.generate (f.out t) T (S.card - T.card) ∧ t ≤ i ∧
    (a i ≤ t ∨ ∃ d ∈ arcs f a i S, d.1 = t)

theorem read_points (v : Visits g a B) (p : Supplies g a (points f) R)
    (s : S ⊆ g i) (q : 2 ≤ S.card) (h : ¬(arcs f a i S).Nonempty) :
    Readable f a i S R := by
  obtain ⟨t,m,l,r⟩ := p s q fun _ b => without_arcs f v s h b
  exact ⟨t,S,mem_union_left _ m,q,le_rfl,by simp [Storage.generate],r,.inl l⟩

theorem read_pair (v : Visits g a B) (q : S.card = 2)
    (h : (arcs f a i S).Nonempty) : Readable f a i S R := by
  obtain ⟨d,m⟩ := h
  obtain ⟨c,l,r,n,p,_⟩ := mem_filter.mp m
  have sub : ({d.2.1,d.2.2} : Finset α) ⊆ S := insert_subset l (singleton_subset_iff.mpr r)
  have eq := eq_of_subset_of_card_le sub (by simp [n,q])
  refine ⟨d.1,S,mem_union_right _ ?_,q.ge,le_rfl,by simp [Storage.generate],
    p.trans (v.low _),.inr ⟨d,m,rfl⟩⟩
  exact mem_image.mpr ⟨d,c,Prod.ext rfl eq⟩

end
end Voronoi.Spans
