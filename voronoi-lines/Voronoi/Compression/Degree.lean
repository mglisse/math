import Voronoi.Compression.Fans

/-!
# Bounding a degree by the number of words at the opposite endpoints
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {C : ι → α → α → Prop} {U W : Finset ι}
variable {L R : Bool → α → α} {Y : ι → Track α}
variable {N B A : ℕ}

variable [Fintype ι]

def word (Y : ι → Track α) (M : ℕ) (e : α) (i : ι) : Fin (M+1) :=
  ⟨min M (Y i true 0 e),Nat.lt_succ_of_le (min_le_left ..)⟩

omit [Fintype ι] in
theorem words_differ (v : Tested V E W N k C Y h M) (many : k < W.card)
    (room : 2 ≤ N) (t : Tournament C) (x : e ∈ E) (y : f ∈ E)
    (same : V false e = V false f) (ne : e ≠ f) : word Y M e ≠ word Y M f := by
  intro eq
  have n : ({e,f} : Finset α).card ≤ N := by simp [ne,room]
  obtain ⟨i,m,s⟩ := v _ (insert_subset x (singleton_subset_iff.mpr y)) n W Subset.rfl many
  have p : e ∈ ({e,f} : Finset α) := by simp
  have q : f ∈ ({e,f} : Finset α) := by simp
  have d := congrArg Fin.val (congrFun eq i)
  simp only [word,min_eq_right (s.cap p true 0 (Nat.zero_le _)),
    min_eq_right (s.cap q true 0 (Nat.zero_le _))] at d
  by_cases a : C i e f
  · exact (s.order p q true same a 0 (Nat.zero_le _)).ne d
  · exact (s.order q p true same.symm (t.flip _ ne a) 0 (Nat.zero_le _)).ne d.symm

theorem degree (v : Tested V E W N k C Y h M) (many : k < W.card)
    (room : 2 ≤ N) (t : Tournament C) : ThinAt V E ((M+1)^Fintype.card ι) := by
  refine Thin.of_charged ⟨star E (V false),fun _ => ∅,?_,by simp,
    fun _ m => Or.inl (mem_filter.mpr ⟨m,rfl⟩)⟩
  intro x
  refine (card_le_card_of_injOn (t:=univ) (word Y M) (fun _ _ => mem_univ _) ?_).trans_eq
    (by simp)
  intro e m f n eq
  obtain ⟨a,r⟩ := mem_filter.mp m
  obtain ⟨b,l⟩ := mem_filter.mp n
  exact of_not_not fun d => words_differ v many room t a b (r.trans l.symm) d eq

end
end Voronoi.Compression
