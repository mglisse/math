import Voronoi.Exponent.Storage

/-!
# Short paths from a root to all edges of a smaller dense graph

This is the one-step graph reduction of §2 of EXPONENT.md. The proof
is by growth of successive distance layers, with an invariant bounding
the edges back to the earlier layers. It works for arbitrary simple
graphs, and requires no fixed-length subdivision theorem.
-/

namespace Voronoi.Exponent.Layers

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def Simple (E : α → α → Prop) : Prop :=
  (∀ ⦃x y⦄, E x y → E y x) ∧ ∀ x, ¬ E x x

/-- Count ordered adjacent pairs with first and second endpoint in
specified finite sets. -/
noncomputable def arcs (E : α → α → Prop) (A B : Finset α) : ℕ :=
  ∑ x ∈ A, (B.filter (E x)).card

structure Core (E : α → α → Prop) (V : Finset α) (D : ℕ) : Prop where
  ne : V.Nonempty
  deg : ∀ x ∈ V, D < (V.filter (E x)).card

variable {E F : α → α → Prop} {V A B W U S : Finset α} {x y o : α} {D X q : ℕ}

omit [DecidableEq α] in
theorem arcs_mono (h : A ⊆ U) (k : ∀ a ∈ A, ∀ b ∈ B, E a b → b ∈ V ∧ F a b) :
    arcs E A B ≤ arcs F U V := by
  refine (sum_le_sum (g:=fun a => (V.filter (F a)).card) ?_).trans
    (sum_le_sum_of_subset_of_nonneg h (by intros; omega))
  intro a ha
  apply card_le_card
  intro b hb
  obtain ⟨hb,ab⟩ := mem_filter.mp hb
  exact mem_filter.mpr (k _ ha _ hb ab)

omit [DecidableEq α] in
theorem arcs_comm (h : Simple E) (A B : Finset α) : arcs E A B = arcs E B A := by
  have expand (A B : Finset α) : arcs E A B = ∑ a ∈ A, ∑ b ∈ B, if E a b then 1 else 0 := by
    unfold arcs
    simp
  rw [expand A B,expand B A,sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by
    simp only [show E a b ↔ E b a from ⟨fun p => h.1 p,fun p => h.1 p⟩]

theorem arcs_erase (h : Simple E) (hx : x ∈ V) :
    arcs E V V = arcs E (V.erase x) (V.erase x) + 2*(V.filter (E x)).card := by
  have part (S : Finset α) :
      arcs E V S = (S.filter (E x)).card + arcs E (V.erase x) S :=
    (add_sum_erase _ _ hx).symm
  have eq : (V.erase x).filter (E x) = V.filter (E x) := by
    ext y
    simp only [mem_filter,mem_erase]
    exact ⟨fun g => ⟨g.1.2,g.2⟩,fun g => ⟨⟨by rintro rfl; exact h.2 _ g.2,g.1⟩,g.2⟩⟩
  rw [part V,arcs_comm h _ V,part _,eq]
  omega

/-- Removing vertices of small degree. -/
theorem core (h : Simple E) (rich : 2*D*V.card < arcs E V V) :
    ∃ U ⊆ V, Core E U D := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    have ne : V.Nonempty := by
      by_contra hn
      simp [Finset.not_nonempty_iff_eq_empty.mp hn,arcs] at rich
    by_cases small : ∃ x ∈ V, (V.filter (E x)).card ≤ D
    · obtain ⟨x,hx,low⟩ := small
      have del : 2*D*(V.erase x).card < arcs E (V.erase x) (V.erase x) := by
        have eq : V.card = (V.erase x).card + 1 := (card_erase_add_one hx).symm
        rw [arcs_erase h hx,eq,mul_add,mul_one] at rich
        omega
      obtain ⟨U,hu,hc⟩ := ih _ (erase_ssubset hx) del
      exact ⟨U,hu.trans (erase_subset _ _),hc⟩
    · push Not at small
      exact ⟨V,Subset.refl _,ne,small⟩

/-- Paths are stored via reachability in the set. Every property
holding at the root and closed under edges in S holds throughout S. -/
structure Rooted (E : α → α → Prop) (o : α) (S : Finset α) : Prop where
  root : o ∈ S
  reach : ∀ P : α → Prop, P o →
    (∀ x ∈ S, ∀ y ∈ S, E x y → P x → P y) → ∀ x ∈ S, P x

omit [DecidableEq α] in
theorem Rooted.single (E : α → α → Prop) (o : α) : Rooted E o {o} := by
  refine ⟨mem_singleton_self _,?_⟩
  intro P po _ x hx
  rwa [mem_singleton.mp hx]

theorem Rooted.step (a : Rooted E o S) (hx : x ∈ S) (xy : E x y) :
    Rooted E o (insert y S) := by
  refine ⟨mem_insert_of_mem a.root,?_⟩
  intro P po closed
  have all := a.reach P po (fun u hu v hv => closed u (mem_insert_of_mem hu) v
    (mem_insert_of_mem hv))
  intro v hv
  rcases mem_insert.mp hv with rfl|hs
  · exact closed x (mem_insert_of_mem hx) _ (mem_insert_self _ _) xy (all x hx)
  · exact all v hs

omit [DecidableEq α] in
theorem Rooted.mono (a : Rooted E o S) (sub : ∀ ⦃x y⦄, E x y → F x y) :
    Rooted F o S :=
  ⟨a.root,fun P po closed => a.reach P po
    (fun x hx y hy xy => closed x hx y hy (sub xy))⟩

/-- A single breadth-first layer with enough information to grow it. -/
structure Frontier (E : α → α → Prop) (V : Finset α) (o : α)
    (W A : Finset α) (i D : ℕ) : Prop where
  earlier : W ⊆ V
  active : A ⊆ V
  fresh : Disjoint W A
  boundary : ∀ u ∈ W, ∀ v ∈ V, E u v → v ∈ W ∨ v ∈ A
  back : arcs E A W ≤ 4*D*A.card
  reach : ∀ a ∈ A, ∃ P ⊆ W, Rooted E o P ∧ P.card ≤ i ∧ ∃ x ∈ P, E x a

omit [DecidableEq α] in
theorem initial (h : Simple E) (ho : o ∈ V) (pd : 0 < D) :
    Frontier E V o {o} (V.filter (E o)) 1 D := by
  refine ⟨singleton_subset_iff.mpr ho,filter_subset _ _,?_,?_,?_,?_⟩
  · simp [h.2 o]
  · intro u hu v hv e
    rw [mem_singleton.mp hu] at e
    exact Or.inr (mem_filter.mpr ⟨hv,e⟩)
  · unfold arcs
    refine (sum_le_sum (g:=fun _ => 1) ?_).trans ?_
    · intro a _
      exact (card_filter_le _ _).trans (by simp)
    · simp only [sum_const,nsmul_eq_mul,mul_one]
      exact Nat.le_mul_of_pos_left _ (by omega)
  · intro a ha
    exact ⟨{o},Subset.refl _,Rooted.single E o,by simp,o,mem_singleton_self _,
      (mem_filter.mp ha).2⟩

noncomputable def forward (E : α → α → Prop) (V W A : Finset α) :=
  V.filter (fun y => y ∉ W ∧ y ∉ A ∧ ∃ x ∈ A, E x y)

def incident (E : α → α → Prop) (A : Finset α) (x y : α) : Prop :=
  E x y ∧ (x ∈ A ∨ y ∈ A)

omit [DecidableEq α] in
theorem incident_simple (h : Simple E) : Simple (incident E A) :=
  ⟨fun _ _ g => ⟨h.1 g.1,g.2.symm⟩,fun x g => h.2 x g.1⟩

theorem split_arcs (E : α → α → Prop) (V A W : Finset α)
    (b : B = forward E V W A) :
    arcs E A V ≤ arcs E A W + arcs (incident E A) (A ∪ B) (A ∪ B) := by
  have a : arcs E A V ≤ arcs E A W + arcs (incident E A) A (A ∪ B) := by
    unfold arcs
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    by_cases hw : y ∈ W
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,e⟩)
    have mem : y ∈ A ∪ B := by
      by_cases ha : y ∈ A
      · exact mem_union_left _ ha
      rw [b]
      exact mem_union_right _ (mem_filter.mpr ⟨hy,hw,ha,x,hx,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,e,Or.inl hx⟩)
  exact a.trans (Nat.add_le_add_left (arcs_mono subset_union_left
    (by intro x _ y hy g; exact ⟨hy,g⟩)) _)

variable {i : ℕ}

theorem Frontier.back_next (f : Frontier E V o W A i D) (h : Simple E)
    (b : B = forward E V W A) :
    arcs E B (W ∪ A) ≤ arcs (incident E A) (A ∪ B) (A ∪ B) := by
  apply arcs_mono subset_union_right
  intro x hx y hy e
  have ha : y ∈ A := by
    rcases mem_union.mp hy with hw|ha
    · rw [b] at hx
      obtain ⟨v,nw,na,_⟩ := mem_filter.mp hx
      exact ((f.boundary y hw x v (h.1 e)).elim nw na).elim
    · exact ha
  exact ⟨mem_union_left _ ha,e,Or.inr ha⟩

theorem Frontier.advance (f : Frontier E V o W A i D)
    (b : B = forward E V W A) (back : arcs E B (W ∪ A) ≤ 4*D*B.card) :
    Frontier E V o (W ∪ A) B (i+1) D := by
  subst B
  refine ⟨union_subset f.earlier f.active,filter_subset _ _,?_,?_,back,?_⟩
  · rw [disjoint_left]
    intro x hx hb
    obtain ⟨_,nw,na,_⟩ := mem_filter.mp hb
    exact (mem_union.mp hx).elim nw na
  · intro x hx y hy g
    rcases mem_union.mp hx with w|a
    · exact Or.inl (mem_union.mpr (f.boundary _ w _ hy g))
    by_cases m : y ∈ W ∪ A
    · exact Or.inl m
    have nm := not_or.mp (mt mem_union.mpr m)
    exact Or.inr (mem_filter.mpr ⟨hy,nm.1,nm.2,x,a,g⟩)
  · intro a ha
    obtain ⟨_,_,_,x,hx,g⟩ := mem_filter.mp ha
    obtain ⟨P,sub,conn,bound,y,hy,edge⟩ := f.reach _ hx
    refine ⟨insert x P,insert_subset (mem_union_right _ hx) (sub.trans subset_union_left),
      conn.step hy edge,?_,x,mem_insert_self _ _,g⟩
    exact (card_insert_le x P).trans (Nat.add_le_add_right bound 1)

omit [DecidableEq α] in
theorem Core.many (c : Core E V D) (sub : A ⊆ V) (ne : A.Nonempty) :
    D*A.card < arcs E A V := by
  have all := sum_lt_sum_of_nonempty ne
    (f:=fun _ => D) (g:=fun x => (V.filter (E x)).card) (fun x hx => c.deg _ (sub hx))
  simpa [arcs,mul_comm] using all

theorem growth (f : Frontier E V o W A i D)
    (core : Core E V (8*X*D)) (px : 1 ≤ X) (pd : 0 < D) (ne : A.Nonempty)
    (b : B = forward E V W A)
    (few : arcs (incident E A) (A ∪ B) (A ∪ B) ≤ 2*D*(A ∪ B).card) :
    X*A.card < B.card := by
  have bound := (core.many f.active ne).trans_le ((split_arcs _ _ _ _ b).trans
    (Nat.add_le_add f.back (few.trans (Nat.mul_le_mul_left _ (card_union_le _ _)))))
  have u := Nat.mul_le_mul_right (D*A.card) px
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*D by omega)
  linarith only [bound,u]

/-- The smaller graph (F,S) is contained in (E,V), and all its
edges are adjacent to short connected sets through the same root.
These sets avoid *all* vertices of the smaller graph. -/
structure Reduction (E F : α → α → Prop) (V S : Finset α) (q : ℕ) : Prop where
  sub : S ⊆ V
  edges : ∀ ⦃x y⦄, F x y → E x y
  path : ∃ o, ∀ x ∈ S, ∀ y ∈ S, F x y →
    ∃ P ⊆ V, Disjoint P S ∧ Rooted E o P ∧ P.card ≤ q ∧
      ∃ z ∈ P, E z x ∨ E z y

theorem Frontier.reduce (f : Frontier E V o W A i D) (b : B = forward E V W A)
    (s : S ⊆ A ∪ B) (size : i ≤ q) :
    Reduction E (incident E A) V S q := by
  have v : B ⊆ V := by rw [b]; exact filter_subset _ _
  have ws : Disjoint W S := by
    refine disjoint_left.mpr fun x hx hs => ?_
    rcases mem_union.mp (s hs) with a|m
    · exact disjoint_left.mp f.fresh hx a
    · rw [b] at m
      exact (mem_filter.mp m).2.1 hx
  refine ⟨s.trans (union_subset f.active v),fun _ _ g => g.1,o,?_⟩
  intro x _ y _ g
  rcases g.2 with m|m
  · obtain ⟨P,sub,conn,bound,z,hz,e⟩ := f.reach _ m
    exact ⟨P,sub.trans f.earlier,ws.mono_left sub,conn,bound.trans size,z,hz,Or.inl e⟩
  · obtain ⟨P,sub,conn,bound,z,hz,e⟩ := f.reach _ m
    exact ⟨P,sub.trans f.earlier,ws.mono_left sub,conn,bound.trans size,z,hz,Or.inr e⟩

/-- Either a layer works or the frontiers grow by more than X at
every step, impossible since the whole graph has at most X^q vertices. -/
theorem reduction (h : Simple E) (hv : V.card ≤ X^q) (px : 1 ≤ X) (pd : 0 < D)
    (c : Core E V (8*X*D)) :
    ∃ F S, Simple F ∧ Core F S D ∧ Reduction E F V S q := by
  obtain ⟨o,ho⟩ := c.ne
  by_contra fail
  have grow (i : ℕ) (hi : i ≤ q) :
      ∃ W A, Frontier E V o W A (i+1) D ∧ X^i < A.card := by
    induction i with
    | zero =>
      have d := c.deg _ ho
      refine ⟨_,_,initial h ho pd,?_⟩
      rw [pow_zero]
      exact lt_of_le_of_lt (by exact Nat.one_le_of_lt (by positivity)) d
    | succ i ih =>
      obtain ⟨W,A,f,size⟩ := ih (by omega)
      let B := forward E V W A
      have few : arcs (incident E A) (A ∪ B) (A ∪ B) ≤ 2*D*(A ∪ B).card := by
        by_contra! rich
        obtain ⟨S,sub,core'⟩ := core (incident_simple h) rich
        exact fail ⟨_,_,incident_simple h,core',f.reduce rfl sub hi⟩
      have ne := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) size)
      have more := growth f c px pd ne rfl few
      have more' : A.card ≤ B.card :=
        (Nat.le_mul_of_pos_left _ px).trans more.le
      have back : arcs E B (W ∪ A) ≤ 4*D*B.card := by
        have a := (f.back_next h rfl).trans
          (few.trans (Nat.mul_le_mul_left _ (card_union_le _ _)))
        linarith only [a,Nat.mul_le_mul_left D more']
      refine ⟨W ∪ A,B,f.advance rfl back,?_⟩
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ size.le).trans_lt more
  obtain ⟨_,_,f,enough⟩ := grow q le_rfl
  exact enough.not_ge ((card_le_card f.active).trans hv)

end Voronoi.Exponent.Layers
