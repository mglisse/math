import Voronoi.Exponent.Relabel
import Voronoi.Exponent.RankSplit

/-!
# Local graph tests at one node

The labels may take part in different lists of classes. Only the maximum
length of a list enters the counting program. The classes are represented
here by the graphs themselves. A graph may cover any subset of its edges.
-/

namespace Voronoi.Exponent

open Finset
open scoped Classical

variable {α β ι ν : Type} {q h m L L' B R b : ℕ}

namespace Layers

variable [DecidableEq α] {V : Finset α} {F G : α → α → Prop}

theorem Branch.weaken {M : Finset (α × α)} {A : Finset α} (a : Branch F M A q)
    (sub : ∀ ⦃x y⦄, F x y → G x y) : Branch G M A q := by
  obtain ⟨o,root⟩ := a.connected
  refine ⟨a.small,⟨o,root.mono sub⟩,a.fresh,?_⟩
  intro e he
  obtain ⟨x,hx,f⟩ := a.adjacent e he
  exact ⟨x,hx,f.imp (fun g => sub g) fun g => sub g⟩

theorem Model.weaken (a : Model F V q) (sub : ∀ ⦃x y⦄, F x y → G x y) :
    Model G V q := by
  obtain ⟨S,hs,c,M,t,d,A,ha,B,hb,C,hc,ab,ac,bc,u,v,w⟩ := a
  refine ⟨S,hs,c,M,⟨?_,t.disj⟩,d,A,ha,B,hb,C,hc,ab,ac,bc,
    u.weaken sub,v.weaken sub,w.weaken sub⟩
  intro e he
  obtain ⟨x,y,f⟩ := t.mem e he
  exact ⟨x,y,sub f⟩

end Layers

namespace Count

variable [DecidableEq α] {V : Finset α} {F H : α → α → Prop}

def Sparse (V : Finset α) (F : α → α → Prop) (q L : ℕ) : Prop :=
  ∃ A : α → Finset (α → α → Prop), (∀ x, (A x).card ≤ L) ∧
  ∀ x y, F x y → ∃ G ∈ A x, G ∈ A y ∧ Layers.Simple G ∧ ¬ Layers.Model G V q ∧ G x y

def either (F : α → α → Prop) (x y : α) : Prop := F x y ∨ F y x

omit [DecidableEq α] in
theorem either_simple (ne : ∀ x, ¬ F x x) : Layers.Simple (either F) :=
  ⟨fun _ _ h => Or.symm h, fun x h => h.elim (ne x) (ne x)⟩

namespace Sparse

theorem of_graph (G : α → α → Prop) (s : Layers.Simple G) (e : ¬ Layers.Model G V q)
    (sub : ∀ ⦃x y⦄, F x y → G x y) : Sparse V F q 1 :=
  ⟨fun _ => {G},fun _ => (card_singleton _).le,fun _ _ f =>
    ⟨G,mem_singleton_self _,mem_singleton_self _,s,e,sub f⟩⟩

theorem base (ne : ∀ x, ¬ F x x) (e : ¬ Layers.Model (either F) V q) :
    Sparse V F q 1 :=
  of_graph _ (either_simple ne) e fun _ _ f => Or.inl f

theorem empty (n : ∀ x y, ¬ F x y) : Sparse V F q L :=
  ⟨fun _ => ∅,by simp,fun x y f => (n x y f).elim⟩

theorem mono (s : Sparse V H q L) (sub : ∀ ⦃x y⦄, F x y → H x y) : Sparse V F q L := by
  obtain ⟨A,bound,cov⟩ := s
  exact ⟨A,bound,fun _ _ f => cov _ _ (sub f)⟩

theorem symm (s : Sparse V F q L) : Sparse V (fun x y => F y x) q L := by
  obtain ⟨A,bound,cov⟩ := s
  refine ⟨A,bound,?_⟩
  intro x y g
  obtain ⟨G,b,a,t,e,f⟩ := cov y x g
  exact ⟨G,a,b,t,e,t.1 f⟩

theorem grow (s : Sparse V F q L) (le : L ≤ L') : Sparse V F q L' := by
  obtain ⟨A,bound,cov⟩ := s
  exact ⟨A,fun x => (bound x).trans le,cov⟩

theorem union (s : Sparse V F q L) (t : Sparse V H q L') :
    Sparse V (fun x y => F x y ∨ H x y) q (L+L') := by
  obtain ⟨A,ab,ac⟩ := s
  obtain ⟨C,cb,cc⟩ := t
  refine ⟨fun x => A x ∪ C x,fun x =>
    (card_union_le _ _).trans (Nat.add_le_add (ab x) (cb x)),?_⟩
  intro x y f
  rcases f with f|g
  · obtain ⟨G,a,b,r⟩ := ac x y f
    exact ⟨G,mem_union_left _ a,mem_union_left _ b,r⟩
  · obtain ⟨G,a,b,r⟩ := cc x y g
    exact ⟨G,mem_union_right _ a,mem_union_right _ b,r⟩

theorem collect (A : α → Finset β) (G : β → α → α → Prop)
    (bound : ∀ x, (A x).card ≤ m)
    (cover : ∀ x y, F x y → ∃ c ∈ A x, c ∈ A y ∧ G c x y)
    (test : ∀ c, Sparse V (G c) q L) : Sparse V F q (m*L) := by
  choose D budget step using test
  refine ⟨fun x => (A x).biUnion fun c => D c x, ?_, ?_⟩
  · intro x
    exact (Storage.union_card_le _ _ (fun c _ => budget c x)).trans
      (Nat.mul_le_mul_right _ (bound x))
  · intro x y f
    obtain ⟨c,hx,hy,g⟩ := cover x y f
    obtain ⟨T,tx,ty,t⟩ := step c x y g
    exact ⟨T,mem_biUnion.mpr ⟨c,hx,tx⟩,mem_biUnion.mpr ⟨c,hy,ty⟩,t⟩

theorem codes (A : Finset β) (G : β → α → α → Prop) (bound : A.card ≤ m)
    (cover : ∀ x y, F x y → ∃ c ∈ A, G c x y)
    (test : ∀ c ∈ A, Sparse V (G c) q L) : Sparse V F q (m*L) := by
  refine collect (fun _ => A) (fun c x y => c ∈ A ∧ G c x y) (fun _ => bound) ?_ ?_
  · intro x y f
    obtain ⟨c,h,g⟩ := cover x y f
    exact ⟨c,h,h,h,g⟩
  · intro c
    by_cases hc : c ∈ A
    · exact (test c hc).mono fun _ _ g => g.2
    · exact empty fun _ _ h => hc h.1

theorem finite [Fintype β] (G : β → α → α → Prop) (bound : Fintype.card β ≤ m)
    (cover : ∀ x y, F x y → ∃ c, G c x y)
    (test : ∀ c, Sparse V (G c) q L) : Sparse V F q (m*L) := by
  refine codes univ G (by simpa) ?_ (fun c _ => test c)
  intro x y f
  obtain ⟨c,e⟩ := cover x y f
  exact ⟨c,mem_univ _,e⟩

end Sparse

/-- All pairs recorded at exactly this node of the current stage. -/
def Live {A : α × α → Finset ι} {p : Traces ι ν} (r : ∀ e, Stage p (A e) h B R b)
    (u : ℕ × ν) (x y : α) : Prop :=
  ∃ i ∈ A (x,y), (r (x,y)).stop i < h ∧ p.atDepth ((r (x,y)).stop i) i = u

theorem Sparse.program {A : α × α → Finset ι} {p : Traces ι ν}
    (r : ∀ e, Stage p (A e) h B R b)
    (cover : ∀ u, Sparse V (Live r u) q L) :
    Nonempty (Program V A p (α → α → Prop) q h L B R b) := by
  choose D bound listed using cover
  let G (u : ℕ × ν) (T : α → α → Prop) (x y : α) :=
    T x y ∧ T ∈ D u x ∧ T ∈ D u y ∧ Layers.Simple T ∧ ¬ Layers.Model T V q
  refine ⟨⟨r,G,D,⟨?_,?_,bound,?_⟩,?_⟩⟩
  · intro u T
    exact ⟨fun _ _ ⟨g,x,y,s,e⟩ => ⟨s.1 g,y,x,s,e⟩,fun x h => h.2.2.2.1.2 x h.1⟩
  · intro u T a
    obtain ⟨x,y,g⟩ := a.edge
    exact g.2.2.2.2 (a.weaken fun _ _ t => t.1)
  · exact fun _ _ _ _ g => g.2.1
  · rintro ⟨x,y⟩ i hi t
    obtain ⟨T,a,d,s,e,g⟩ := listed _ x y ⟨i,hi,t,rfl⟩
    exact ⟨T,g,a,d,s,e⟩


section RankSplit

omit [DecidableEq α]
variable {γ : Type} [LinearOrder γ] {W : Finset γ} {G : γ → γ → Prop}

/-- Split ordered pairs by a common cut in any real statistic. It is
legitimate to choose a new order inside each resulting graph. -/
theorem Sparse.rank (f : γ → ℝ) (size : W.card ≤ 2^h)
    (ends : ∀ ⦃x y⦄, G x y → x ∈ W ∧ y ∈ W ∧ x ≠ y)
    (test : ∀ (T : γ → γ → Prop) (left : γ → Prop),
      (∀ ⦃x y⦄, T x y → G x y) →
      (∀ ⦃x y⦄, T x y → (left x ↔ ¬ left y)) →
      (∀ ⦃x y u v⦄, either T x u → either T y v → left x → ¬ left y → f x ≤ f y) →
      Sparse W T q L) : Sparse W G q (h*L) := by
  let A := Rank.active W f h
  let side := fun (t : ℕ × ℕ) (x : γ) => Rank.left (Rank.index W f x) t.1
  let T (t : ℕ × ℕ) (x y : γ) :=
    G x y ∧ t ∈ A x ∧ t ∈ A y ∧ (side t x ↔ ¬ side t y)
  refine collect A T (Rank.active_bound _ _ _) ?_ ?_
  · intro x y g
    obtain ⟨a,b,d⟩ := ends g
    obtain ⟨t,l,r,e⟩ := Rank.common W f size a b d
    exact ⟨t,l,r,g,l,r,e⟩
  · intro t
    have mem {x u} (a : either (T t) x u) : x ∈ W ∧ t ∈ A x :=
      a.elim (fun z => ⟨(ends z.1).1,z.2.1⟩) fun z => ⟨(ends z.1).2.1,z.2.2.1⟩
    refine test (T t) (side t) (fun _ _ g => g.1) (fun _ _ g => g.2.2.2) ?_
    intro x y u v a b l r
    exact Rank.ordered (mem a).1 (mem b).1 (mem a).2 (mem b).2 l r

end RankSplit

end Count

end Voronoi.Exponent
