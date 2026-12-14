import Voronoi.Exponent.Active

/-!
# A small subgraph with minimum degree at least two

The ordering tests on edge witnesses rule out every nonempty
minimum-degree-two graph. We pass directly from the model in the
count to such a graph, using just two of its three branches.
-/

namespace Voronoi.Exponent.Layers

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : α → α → Prop}
variable {V A B S : Finset α} {M : Finset (α × α)} {a b : α} {q : ℕ}

theorem Rooted.grow (r : Rooted G a A) (ha : a ∈ S) (proper : ¬ A ⊆ S) :
    ∃ x ∈ S, ∃ y ∈ A, y ∉ S ∧ G x y := by
  by_contra! h
  exact proper (fun y hy => r.reach (· ∈ S) ha
    (fun x _ y hy g hx => by_contra fun no => h x hx y hy no g) _ hy)

theorem Rooted.size (r : Rooted G a A) (simple : Simple G) :
    2*A.card ≤ arcs G A A + 2 := by
  have grow (k : ℕ) : ∀ S ⊆ A, a ∈ S → A.card ≤ S.card+k →
      2*S.card ≤ arcs G S S + 2 → 2*A.card ≤ arcs G A A + 2 := by
    induction k with
    | zero =>
      intro S sub _ card size
      rwa [eq_of_subset_of_card_le sub (by omega)] at size
    | succ k ih =>
      intro S sub ha card size
      by_cases end' : A ⊆ S
      · rwa [Subset.antisymm sub end'] at size
      obtain ⟨x,hx,y,hy,fresh,edge⟩ := r.grow ha end'
      have inc := insert_subset hy sub
      have count := card_insert_of_notMem fresh
      have n : 0 < ((insert y S).filter (G y)).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_insert_of_mem hx,simple.1 edge⟩⟩
      apply ih _ inc (mem_insert_of_mem ha) (by omega)
      rw [arcs_erase simple (mem_insert_self _ _),erase_insert fresh]
      omega
  exact grow A.card {a} (singleton_subset_iff.mpr r.root) (mem_singleton_self _) (by omega)
    (by simp)

theorem Branch.full (br : Branch G M A q) (simple : Simple G) (m : Matching G V M)
    (ra : Rooted G a A) : Rooted G a (used M ∪ A) := by
  let S := used M ∪ A
  refine ⟨mem_union_right _ ra.root,?_⟩
  intro P base step x hx
  rcases mem_union.mp hx with first|last
  · obtain ⟨e,he,hx⟩ := mem_biUnion.mp first
    have sub : ends e ∪ A ⊆ S := union_subset_union (ends_used he) (Subset.refl _)
    exact (br.attach simple m ra he).reach P base
      (fun i hi j hj => step _ (sub hi) _ (sub hj)) x (mem_union_left _ hx)
  · exact ra.reach P base (fun i hi j hj =>
      step i (mem_union_right _ hi) j (mem_union_right _ hj)) x last

theorem Branch.links (br : Branch G M B q) (simple : Simple G) (m : Matching G V M)
    (sub : used M ⊆ S) : M.card ≤ arcs G S B := by
  have one (e : α × α) (he : e ∈ M) : ∃ y ∈ ends e, 1 ≤ (B.filter (G y)).card := by
    obtain ⟨x,hx,g⟩ := br.adjacent e he
    rcases g with h|h
    · exact ⟨e.1,by simp [ends],card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,simple.1 h⟩⟩⟩
    · exact ⟨e.2,by simp [ends],card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,simple.1 h⟩⟩⟩
  obtain ⟨o,_⟩ := br.connected
  haveI : Nonempty α := ⟨o⟩
  choose! f mem count using one
  have inj : Set.InjOn f (M : Set (α × α)) := by
    intro e he g hg eq
    by_contra ne
    exact disjoint_left.mp (m.disj _ he _ hg ne) (mem _ he) (eq.symm ▸ mem _ hg)
  have incl : M.image f ⊆ S := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact sub (ends_used he (mem _ he))
  calc
    M.card = ∑ _e ∈ M, (1 : ℕ) := by simp
    _ ≤ ∑ e ∈ M, (B.filter (G (f e))).card :=
      sum_le_sum count
    _ = ∑ y ∈ M.image f, (B.filter (G y)).card := by rw [sum_image inj]
    _ ≤ arcs G S B := sum_le_sum_of_subset_of_nonneg incl (by intros; omega)

theorem merged (simple : Simple G) (disj : Disjoint A B) :
    arcs G (A ∪ B) (A ∪ B) = arcs G A A + arcs G B B + 2*arcs G A B := by
  have u (X : Finset α) : arcs G (A ∪ B) X = arcs G A X + arcs G B X :=
    sum_union disj
  rw [u,arcs_comm simple A (A ∪ B),arcs_comm simple B (A ∪ B),u,u,arcs_comm simple B A]
  omega

theorem Model.core (m : Model G V q) (simple : Simple G) :
    ∃ W ⊆ V, W.card ≤ 9*q+6 ∧ Core G W 1 := by
  obtain ⟨S,sub,sz,M,match',count,A,sa,B,sb,C,_,disj,_,_,ba,bb,_⟩ := m
  let U := used M ∪ A
  have us : U ⊆ S := union_subset match'.used_sub sa
  have d : Disjoint U B := disjoint_union_left.mpr ⟨bb.fresh.symm,disj⟩
  obtain ⟨a,ra⟩ := ba.connected
  obtain ⟨b,rb⟩ := bb.connected
  have left : 2*U.card ≤ arcs G U U + 2 := (ba.full simple match' ra).size simple
  have right := rb.size simple
  have links : M.card ≤ arcs G U B := bb.links simple match' subset_union_left
  have high : 2*1*(U ∪ B).card < arcs G (U ∪ B) (U ∪ B) := by
    rw [merged simple d,card_union_of_disjoint d]
    omega
  obtain ⟨W,hw,c⟩ := Layers.core simple high
  have inc := hw.trans (union_subset us sb)
  exact ⟨W,inc.trans sub,(card_le_card inc).trans sz,c⟩

end Voronoi.Exponent.Layers
