import Voronoi.Overlap.Shapes

/-!
# An iterated logarithm per layer
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : ι → Measure β h}
variable {P : ι → α → α → Prop} {u : ι → Group h}

abbrev Word (ι : Type) (h : ℕ) := Finset ι × Shape × (ι → Group h)

def Uses (M : ι → Measure β h) (v w : α → β) (W : Finset ι) (k : ℕ)
    (e : α) (t : Word ι h) :=
  t.1 ⊆ W ∧ 2*k < t.1.card ∧
  ∀ i ∈ t.1, shape (M i) (v e) (w e) (t.2.2 i) t.2.1

theorem Probes.word (p : Probes M P v w E W k) (big : 13*k < W.card)
    (me : e ∈ E) : ∃ t, Uses M v w W k e t := by
  let V (t : Shape) := W.filter (fun i => ∃ g, shape (M i) (v e) (w e) g t)
  suffices ∃ t, 2*k < (V t).card by
    obtain ⟨t,c⟩ := this
    haveI : Nonempty (Group h) := ⟨.inl (false,false)⟩
    choose! r a using (fun i (l : i ∈ V t) => (mem_filter.mp l).2)
    exact ⟨(V t,t,r),filter_subset _ _,c,a⟩
  by_contra! h
  have size := Storage.union_card_le univ V (B:=2*k) (fun i _ => h i)
  rw [card_univ,show Fintype.card Shape = 6 by simp [Shape]] at size
  have num : k < (W \ univ.biUnion V).card := by
    have := le_card_sdiff (t:=W) (s:=univ.biUnion V)
    omega
  obtain ⟨i,m,T,z,d,_⟩ := p _ (singleton_subset_iff.mpr me)
    (by simp) _ sdiff_subset num
  have left := d.left.inside e (by simp)
  have right := d.right.inside e (by simp)
  obtain ⟨t,g,b⟩ := shapes _ _ _ (left.1.trans right.2) (right.1.trans left.2)
  exact (mem_sdiff.mp m).2
    (mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨(mem_sdiff.mp m).1,g,b⟩⟩)

theorem basic_pos (b : ℕ) : 1 ≤ basic b := by
  unfold basic
  exact Nat.succ_le_of_lt (by positivity)

variable [Fintype ι]

theorem Probes.one_word (p : Probes M P v w E W k) (s : SimplePair v w E)
    (t : Tournament P) (r : Shape) (size : 2*k < W.card)
    (cl : ∀ e ∈ E, ∀ i ∈ W, shape (M i) (v e) (w e) (u i) r) :
    Thin v w E (basic (Fintype.card ι)) := by
  rcases r with (_|_)|⟨(_|_),(_|_)⟩
  · exact (p.within s (by omega) cl).mono (basic_pos _)
  · exact ((p.swap.within s.flip (by omega) cl).mono (basic_pos _)).flip
  · exact p.uniform (u:=u) s t size cl
  · exact p.rev.uniform (u:=u) s (reverse t) size cl
  · exact (p.swap.uniform (u:=u) s.flip t size cl).flip
  · exact (p.swap.rev.uniform (u:=u) s.flip (reverse t) size cl).flip

def wordCost (b h : ℕ) := 2^b * (6 * (4 + (Nat.log 2 h + 1)*2)^b) * basic b

theorem Probes.count (p : Probes M P v w E W k) (s : SimplePair v w E)
    (t : Tournament P) (big : 13*k < W.card) :
    Thin v w E (wordCost (Fintype.card ι) h) := by
  let F (a : Word ι h) := E.filter (fun e => Uses M v w W k e a)
  have sub (a) : F a ⊆ E := filter_subset _ _
  have cost : wordCost (Fintype.card ι) h =
      (@univ (Word ι h) _).card * basic (Fintype.card ι) := by
    simp [wordCost,Word,Shape,Group,Band]
  rw [cost]
  refine Thin.cover F (fun a _ => sub a) ?_ ?_
  · intro e me
    obtain ⟨a,u⟩ := p.word big me
    exact ⟨a,mem_univ _,mem_filter.mpr ⟨me,u⟩⟩
  · intro a _
    by_cases non : (F a).Nonempty
    · obtain ⟨x,m⟩ := non
      obtain ⟨l,d,_⟩ := (mem_filter.mp m).2
      exact (p.mono (sub a) l).one_word (u:=a.2.2) (restricted s (sub a)) t a.2.1 d
        (fun _ m => (mem_filter.mp m).2.2.2)
    rw [not_nonempty_iff_eq_empty.mp non]
    simp [Thin]

end
end Voronoi.Log.Cut.Overlap
