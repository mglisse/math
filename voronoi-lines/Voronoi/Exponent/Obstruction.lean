import Voronoi.Exponent.Layers

/-!
# A bounded model of the complete bipartite graph K₃,₃

We construct three disjoint connected sets and three independent
edges, with every set adjacent to every edge. After contraction they
give the six vertices of K₃,₃. All vertex bounds and the resulting
orientation are proved here. The topological implication for planar
graphs uses the standard nonplanarity of K₃,₃ and closure under minors.
-/

namespace Voronoi.Exponent.Layers

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def ends (e : α × α) : Finset α := {e.1,e.2}
def used (M : Finset (α × α)) : Finset α := M.biUnion ends

theorem used_size (M : Finset (α × α)) : (used M).card ≤ M.card * 2 := by
  apply Storage.union_card_le
  intro e _
  exact (card_insert_le _ _).trans (by simp)

theorem ends_used {e : α × α} {M : Finset (α × α)} (he : e ∈ M) : ends e ⊆ used M :=
  fun _ h => mem_biUnion.mpr ⟨e,he,h⟩

structure Matching (E : α → α → Prop) (V : Finset α) (M : Finset (α × α)) : Prop where
  mem : ∀ e ∈ M, e.1 ∈ V ∧ e.2 ∈ V ∧ E e.1 e.2
  disj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)

variable {E F : α → α → Prop} {V A B W U S : Finset α} {M : Finset (α × α)}
variable {x y o : α} {D X q : ℕ}

theorem Matching.used_sub (m : Matching E V M) : used M ⊆ V := by
  intro x hx
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
  obtain ⟨a,b,_⟩ := m.mem _ he
  simp only [ends,mem_insert,mem_singleton] at xe
  rcases xe with rfl|rfl <;> assumption

theorem Matching.lift (m : Matching F S M) (r : Reduction E F V S q) :
    Matching E V M := by
  refine ⟨?_,m.disj⟩
  intro e he
  obtain ⟨a,b,g⟩ := m.mem _ he
  exact ⟨r.sub a,r.sub b,r.edges g⟩

omit [DecidableEq α] in
theorem Core.free (c : Core E V D) (size : A.card ≤ D) :
    ∃ x ∈ V, ∃ y ∈ V, E x y ∧ x ∉ A ∧ y ∉ A := by
  have pick (x : α) (hx : x ∈ V) : ∃ y ∈ V, E x y ∧ y ∉ A := by
    have ns : ¬ V.filter (E x) ⊆ A :=
      fun g => (c.deg x hx).not_ge ((card_le_card g).trans size)
    obtain ⟨y,hy,ny⟩ := not_subset.mp ns
    exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,ny⟩
  obtain ⟨u,hu⟩ := c.ne
  obtain ⟨x,hx,_,nx⟩ := pick _ hu
  obtain ⟨y,hy,g,ny⟩ := pick _ hx
  exact ⟨x,hx,y,hy,g,nx,ny⟩

theorem Core.matching (c : Core E V 4) (k : ℕ) (hk : k ≤ 3) :
    ∃ M, Matching E V M ∧ M.card = k := by
  induction k with
  | zero => exact ⟨∅,⟨by simp,by simp⟩,rfl⟩
  | succ k ih =>
    obtain ⟨M,m,hM⟩ := ih (by omega)
    have small : (used M).card ≤ 4 := (used_size M).trans (by omega)
    obtain ⟨x,hx,y,hy,g,nx,ny⟩ := c.free small
    have ne : (x,y) ∉ M := fun h => nx (ends_used h (by simp [ends]))
    have d : Disjoint (ends (x,y)) (used M) := by simp [ends,nx,ny]
    refine ⟨insert (x,y) M,⟨?_,?_⟩,by rw [card_insert_of_notMem ne,hM]⟩
    · intro e he
      rcases mem_insert.mp he with rfl|hm
      · exact ⟨hx,hy,g⟩
      · exact m.mem _ hm
    · intro e he f hf neq
      rcases mem_insert.mp he with rfl|em <;> rcases mem_insert.mp hf with rfl|fm
      · exact (neq rfl).elim
      · exact d.mono_right (ends_used fm)
      · exact d.symm.mono_left (ends_used em)
      · exact m.disj _ em _ fm neq

/-- A connected branch set adjacent to each of the matching edges. -/
structure Branch (E : α → α → Prop) (M : Finset (α × α)) (A : Finset α) (q : ℕ) :
    Prop where
  small : A.card ≤ 3*q
  connected : ∃ o, Rooted E o A
  fresh : Disjoint A (used M)
  adjacent : ∀ e ∈ M, ∃ z ∈ A, E z e.1 ∨ E z e.2

theorem Branch.lift (br : Branch F M A q) (r : Reduction E F V S q) :
    Branch E M A q := by
  obtain ⟨o,root⟩ := br.connected
  refine ⟨br.small,⟨o,root.mono r.edges⟩,br.fresh,?_⟩
  intro e he
  obtain ⟨z,hz,g⟩ := br.adjacent _ he
  exact ⟨z,hz,g.imp (fun h => r.edges h) (fun h => r.edges h)⟩

/-- Union of three short sets through the common root of one layer. -/
theorem Reduction.branch (r : Reduction E F V S q) (m : Matching F S M)
    (size : M.card = 3) : ∃ A ⊆ V, Disjoint A S ∧ Branch E M A q := by
  obtain ⟨o,root⟩ := r.path
  have pick (e : α × α) (he : e ∈ M) : ∃ P ⊆ V, Disjoint P S ∧ Rooted E o P ∧
      P.card ≤ q ∧ ∃ z ∈ P, E z e.1 ∨ E z e.2 := by
    obtain ⟨a,b,g⟩ := m.mem _ he
    exact root e.1 a e.2 b g
  choose! P sub disj conn card touch using pick
  let A := M.biUnion P
  have inc {e : α × α} (he : e ∈ M) : P e ⊆ A :=
    fun _ h => mem_biUnion.mpr ⟨e,he,h⟩
  have fresh : Disjoint A S := by
    refine disjoint_left.mpr fun x hx hs => ?_
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (disj e he) hxe hs
  have bound : A.card ≤ 3*q := (Storage.union_card_le M P card).trans (by rw [size])
  refine ⟨A,?_,fresh,bound,⟨o,?_⟩,fresh.mono_right m.used_sub,?_⟩
  · intro x hx
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
    exact sub _ he hxe
  · obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < M.card)
    refine ⟨inc he (conn _ he).root,?_⟩
    intro T to' ct x hx
    obtain ⟨f,hf,hxf⟩ := mem_biUnion.mp hx
    exact (conn _ hf).reach T to' (fun y hy z hz => ct y (inc hf hy) z (inc hf hz)) _ hxf
  · intro e he
    obtain ⟨z,hz,g⟩ := touch _ he
    exact ⟨z,inc he hz,g⟩

/-- A bounded K₃,₃ minor model, with the three low-side branch sets
each given by a single matching edge. -/
def Model (E : α → α → Prop) (V : Finset α) (q : ℕ) : Prop :=
  ∃ S ⊆ V, S.card ≤ 9*q+6 ∧ ∃ M : Finset (α × α), Matching E S M ∧ M.card = 3 ∧
  ∃ A ⊆ S, ∃ B ⊆ S, ∃ C ⊆ S,
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
  Branch E M A q ∧ Branch E M B q ∧ Branch E M C q

theorem Model.mono (m : Model E U q) (sub : U ⊆ V) : Model E V q := by
  obtain ⟨S,hS,other⟩ := m
  exact ⟨S,hS.trans sub,other⟩

theorem model_of_core (h : Simple E) (hv : V.card ≤ X^q) (px : 1 ≤ X)
    (c : Core E V (4*(8*X)^3)) : Model E V q := by
  rw [show 4*(8*X)^3 = 8*X*(8*X*(8*X*4)) by ring] at c
  obtain ⟨E₁,V₁,s₁,c₁,r₁⟩ := reduction h hv px (by positivity) c
  have v₁ := (card_le_card r₁.sub).trans hv
  obtain ⟨E₂,V₂,s₂,c₂,r₂⟩ := reduction s₁ v₁ px (by positivity) c₁
  have v₂ := (card_le_card r₂.sub).trans v₁
  obtain ⟨E₃,V₃,_,c₃,r₃⟩ := reduction s₂ v₂ px (by positivity) c₂
  obtain ⟨M,m₃,size⟩ := c₃.matching 3 (by decide)
  have m₂ := m₃.lift r₃
  have m₁ := m₂.lift r₂
  have m := m₁.lift r₁
  obtain ⟨A,ha,da,ba⟩ := r₁.branch m₁ size
  obtain ⟨B,hb,db,bb⟩ := r₂.branch m₂ size
  obtain ⟨C,hc,_,bc⟩ := r₃.branch m₃ size
  let S := A ∪ B ∪ C ∪ used M
  have sub : S ⊆ V := union_subset (union_subset (union_subset ha (hb.trans r₁.sub))
    (hc.trans (r₂.sub.trans r₁.sub))) m.used_sub
  have total : S.card ≤ 9*q+6 := by
    have card := used_size M
    have t := card_union_le (A ∪ B ∪ C) (used M)
    unfold S
    have ba' := ba.small
    have bb' := bb.small
    have bc' := bc.small
    have u := card_union_le A B
    have v := card_union_le (A ∪ B) C
    omega
  have ms : Matching E S M := by
    refine ⟨?_,m.disj⟩
    intro e he
    have pe : ends e ⊆ S := (ends_used he).trans subset_union_right
    exact ⟨pe (by simp [ends]),pe (by simp [ends]),(m.mem e he).2.2⟩
  have left : A ∪ B ∪ C ⊆ S := subset_union_left
  have both : A ∪ B ⊆ S := subset_union_left.trans left
  exact ⟨S,sub,total,M,ms,size,A,subset_union_left.trans both,B,subset_union_right.trans both,
    C,subset_union_right.trans left,da.mono_right hb,da.mono_right (hc.trans r₂.sub),
    db.mono_right hc,ba,bb.lift r₁,(bc.lift r₂).lift r₁⟩

/-- The only geometric input at this point is exclusion of the
bounded model. X can be the ceiling of the q-th root of the total
number of labels. -/
theorem orient (h : Simple E) (hv : V.card ≤ X^q) (px : 1 ≤ X) (excluded : ¬ Model E V q) :
    ∃ out : α → Finset α, (∀ i, (out i).card ≤ 4*(8*X)^3 ∧ out i ⊆ V.filter (E i)) ∧
      ∀ i ∈ V, ∀ j ∈ V, E i j → j ∈ out i ∨ i ∈ out j := by
  apply Storage.orient_low E (fun e => h.1 e)
  intro U sub ne
  by_contra! high
  exact excluded ((model_of_core h ((card_le_card sub).trans hv) px ⟨ne,high⟩).mono sub)

end Voronoi.Exponent.Layers
