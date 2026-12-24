import Voronoi.Runs.Compress

/-!
# Recovering a triple by deleting the head of the earliest active interval
-/

namespace Voronoi.Runs

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A B : α × α → Finset ι} {b n D K L : ℕ}

open Voronoi.Exponent.Storage

variable {S : Finset α} {t : ι} {x y : α} {r : Book α ι}

/-- An interval is useful for a marked set if its labels are distinct and in the set. -/
def Book.useful (r : Book α ι) (S : Finset α) (t : ι) :=
  r.rows.filter fun e => r.active t e ∧ e.2.1 ∈ S ∧ e.2.2 ∈ S ∧ e.2.1 ≠ e.2.2

def Book.decode (r : Book α ι) :=
  r.rows.biUnion fun e => generate (r.out e.1) {e.2.1,e.2.2} 1

omit [Fintype α] [LinearOrder ι] in
theorem decode_size (l : r.degree D) :
    r.decode.card ≤ r.rows.card * (3 * D) := by
  apply union_card_le
  intro e _
  have s : ({e.2.1,e.2.2} : Finset α).card + 1 ≤ 3 := by
    exact Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1
  simpa only [pow_one] using generate_card _ _ (l e.1) 1 s

omit [Fintype α] in
theorem delete (three : S.card = 3) (cov : Covers (r.here t) S)
    (start : (r.useful S t).Nonempty) : S ∈ r.decode := by
  obtain ⟨e,m,first⟩ := exists_min_image (r.useful S t) Prod.fst start
  obtain ⟨_,⟨d,a⟩,i,j,g⟩ := mem_filter.mp m
  have two : (S.erase e.2.2).card = 2 := by rw [card_erase_of_mem j,three]
  obtain ⟨x,u,y,v,w⟩ := one_lt_card.mp (show 1 < (S.erase e.2.2).card by omega)
  obtain ⟨f,h,s⟩ := cov x (mem_of_mem_erase u) y (mem_of_mem_erase v) w
  have k : f.2.1 ∈ S.erase e.2.2 ∧ f.2.2 ∈ S.erase e.2.2 ∧ f.2.1 ≠ f.2.2 := by
    rcases s with ⟨p,q⟩|⟨p,q⟩
    · rw [p,q]; exact ⟨u,v,w⟩
    · rw [p,q]; exact ⟨v,u,w.symm⟩
  obtain ⟨row,pay⟩ := mem_filter.mp h
  have l : e.1 ≤ f.1 ∧ f.1 ≤ t := by
    rcases pay with z|z
    · exact ⟨d.trans_eq z.symm,z.le⟩
    · exact ⟨first f (mem_filter.mpr ⟨row,z,mem_of_mem_erase k.1,
        mem_of_mem_erase k.2.1,k.2.2⟩),z.1⟩
  have p : ({f.2.1,f.2.2} : Finset α) = S.erase e.2.2 :=
    eq_of_subset_of_card_le (insert_subset k.1 (singleton_subset_iff.mpr k.2.1))
      (by simp [k.2.2,two])
  refine mem_biUnion.mpr ⟨f,row,?_⟩
  rw [p,generate,generate, singleton_biUnion]
  exact mem_image.mpr ⟨e.2.2,mem_biUnion.mpr ⟨e.2.1,mem_erase.mpr ⟨g,i⟩,
    a f.1 l.1 l.2⟩,insert_erase j⟩

omit [Fintype α] in
theorem all_bought (three : S.card = 3) (cov : Covers (r.here t) S)
    (miss : S ∉ r.decode) : Covers (r.rows.filter (fun e => e.1 = t)) S := by
  intro x u y v z
  obtain ⟨e,m,d⟩ := cov x u y v z
  obtain ⟨row,l⟩ := mem_filter.mp m
  rcases l with h|h
  · exact ⟨e,mem_filter.mpr ⟨row,h⟩,d⟩
  exfalso
  refine miss (delete three cov ⟨e,mem_filter.mpr ⟨row,h,?_⟩⟩)
  rcases d with ⟨p,q⟩|⟨p,q⟩
  · rw [p,q]; exact ⟨u,v,z⟩
  · rw [p,q]; exact ⟨v,u,z.symm⟩

end
end Voronoi.Runs
