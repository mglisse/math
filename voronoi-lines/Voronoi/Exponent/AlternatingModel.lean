import Voronoi.Exponent.Alternation

/-!
# An elementary graph obstruction for the order test

We only need two of the three connected branch sets. This connects
the geometric exclusion with the precise minor model in the count.
-/

namespace Voronoi.Exponent

open Finset

namespace Layers

variable {α : Type*} [DecidableEq α] {p : α → ℝ} {G : α → α → Prop}
variable {V A B : Finset α} {M : Finset (α × α)} {a b : α} {q : ℕ}

theorem Branch.attach (ba : Branch G M A q) (simple : Simple G)
    (m : Matching G V M) (root : Rooted G a A)
    {e : α × α} (he : e ∈ M) : Rooted G a (ends e ∪ A) := by
  obtain ⟨z,hz,g⟩ := ba.adjacent e he
  have edge := (m.mem e he).2.2
  rcases g with h|h
  · have s := (root.step hz h).step (mem_insert_self _ _) edge
    simpa [ends,insert_comm e.2 e.1] using s
  · have s := (root.step hz h).step (mem_insert_self _ _) (simple.1 edge)
    simpa [ends] using s

theorem two_branches (simple : Simple G) (order : NoAlternation G V p)
    (inj : Set.InjOn p (V : Set α)) (m : Matching G V M) (subA : A ⊆ V) (subB : B ⊆ V)
    (disj : Disjoint A B) (ba : Branch G M A q) (bb : Branch G M B q)
    (ra : Rooted G a A) (rb : Rooted G b B)
    {e f : α × α} (he : e ∈ M) (hf : f ∈ M) (neq : e ≠ f) :
    compatible p a e.1 b f.1 := by
  have ed := ends_used he
  have fd := ends_used hf
  have ds : Disjoint (ends e ∪ A) (ends f ∪ B) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨m.disj _ he _ hf neq,(bb.fresh.mono_right ed).symm⟩,
      ba.fresh.mono_right fd,disj⟩
  exact disjoint_chords simple order inj (union_subset (ed.trans m.used_sub) subA)
    (union_subset (fd.trans m.used_sub) subB) ds (ba.attach simple m ra he)
    (mem_union_left _ (by simp [ends])) (bb.attach simple m rb hf)
    (mem_union_left _ (by simp [ends]))

theorem forbidden (simple : Simple G) (order : NoAlternation G V p)
    (inj : Set.InjOn p (V : Set α)) (m : Matching G V M) (card : M.card = 3)
    (subA : A ⊆ V) (subB : B ⊆ V) (disj : Disjoint A B)
    (ba : Branch G M A q) (bb : Branch G M B q) : False := by
  classical
  obtain ⟨a,ra⟩ := ba.connected
  obtain ⟨b,rb⟩ := bb.connected
  let color := fun e : α × α => decide (side p a b e.1)
  have size : (univ : Finset Bool).card < M.card := by simp [card]
  obtain ⟨e,he,f,hf,neq,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    size (f:=color) (by intro i _; exact mem_univ (color i))
  have h : compatible p a b e.1 f.1 := by
    simpa [color,compatible] using same
  have rep {g : α × α} (hg : g ∈ M) : p b ≠ p g.1 := by
    intro eq
    have mem : g.1 ∈ used M := ends_used hg (by simp [ends])
    have e := inj (subB rb.root) (m.used_sub mem) eq
    exact disjoint_left.mp bb.fresh rb.root (e.symm ▸ mem)
  have dist : p e.1 ≠ p f.1 := by
    intro eq
    have u := inj (m.mem _ he).1 (m.mem _ hf).1 eq
    exact disjoint_left.mp (m.disj _ he _ hf neq) (show e.1 ∈ ends e by simp [ends])
      (by rw [u]; simp [ends])
  exact three_pairings h (two_branches simple order inj m subA subB disj ba bb ra rb he hf neq)
    (two_branches simple order inj m subA subB disj ba bb ra rb hf he neq.symm)
    (rep he) (rep hf) dist

/-- Absence of alternation in a separate order for each small induced
subgraph suffices to rule out the model. -/
theorem ordered_exclusion (simple : Simple G)
    (orders : ∀ S ⊆ V, S.card ≤ 9*q+6 →
      ∃ p : α → ℝ, Set.InjOn p (S : Set α) ∧ NoAlternation G S p) :
    ¬ Model G V q := by
  rintro ⟨S,hS,size,M,m,card,A,sa,B,sb,C,_,disj,_,_,ba,bb,_⟩
  obtain ⟨p,inj,order⟩ := orders S hS size
  exact forbidden simple order inj m card sa sb disj ba bb

end Layers

namespace Local

open Layers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [DecidableEq α] {S : α → Site E} {V : Finset α}
variable {G : α → α → Prop} {q : ℕ}

/-- A close test for each bounded set, all choices allowed to depend
on the set, is sufficient for the outdegree argument. -/
theorem close_exclusion (S : α → Site E) (simple : Simple G)
    (tests : ∀ W ⊆ V, W.card ≤ 9*q+6 →
      ∃ (s : Scale E) (f : Frame E) (O T : E) (u z : ℝ) (dir : Transverse f T u z)
        (θ K ξ η ε : ℝ) (I : Set ℝ), Close s O dir S W θ K ξ η ε I ∧
        Box.Realized (affine s O dir) S W G θ (θ/2) (η*θ/4)) :
    ¬ Model G V q := by
  apply ordered_exclusion simple
  intro W sub size
  obtain ⟨s,f,O,T,u,z,dir,θ,K,ξ,η,ε,I,h,win⟩ := tests W sub size
  exact h.order win

end Local
end Voronoi.Exponent
