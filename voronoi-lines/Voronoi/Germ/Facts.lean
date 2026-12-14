import Voronoi.Germ.Tests

/-!
# Choosing a largest family of records at each point
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {P W : Finset α}

theorem Record.basic (h : Record L V x W) :
    W ⊆ V ∧ W.card = 4 ∧ W ⊆ winners L x ∧ Separate L W x ∧
      Isolated (ties L W) x := by
  obtain ⟨P,i,U,g,m,sel,rfl,u,s,r,_⟩ := h.data
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  have iv : i ∈ V :=
    (mem_inter.mp (show i ∈ V ∩ (winners L x \ P) by rw [sel]; simp)).1
  have p := s.trans (Finset.inter_subset_right : V ∩ P ⊆ P)
  have sub := p.trans g.sub
  have tri := singles_triple (exact_winners _ _).tied r u
  refine ⟨Finset.insert_subset iv (s.trans inter_subset_left),
    by rw [card_insert_of_notMem (fun v => b (p v)),u],
    Finset.insert_subset a sub,?_,g.isolated tri p a b⟩
  intro j hj k hk ne
  rcases mem_insert.mp hj with rfl|e <;> rcases mem_insert.mp hk with rfl|l
  · exact (ne rfl).elim
  · exact ((mem_filter.mp (r l)).2 _ a ne.symm).symm
  · exact (mem_filter.mp (r e)).2 _ a ne
  · exact single_sep _ (r e) _ (r l) ne

theorem best_exists (L : α → Site R3) (x : R3) (V : Finset α) :
    ∃ B, ListAt L V x B ∧ ∀ D, ListAt L V x D → D.card ≤ B.card := by
  let A := V.powerset.powerset.filter (ListAt L V x)
  have m (D) (d : ListAt L V x D) : D ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (fun _ q => mem_powerset.mpr (d.data _ q).basic.1),d⟩
  have a : ListAt L V x ∅ := ⟨by simp,by simp [OnePerPair]⟩
  obtain ⟨B,h,l⟩ := A.exists_max_image Finset.card ⟨∅,m ∅ a⟩
  exact ⟨B,(mem_filter.mp h).2,fun D e => l D (m D e)⟩

def best (L : α → Site R3) (x : R3) (V : Finset α) := (best_exists L x V).choose

theorem best_good (L : α → Site R3) (x : R3) (V : Finset α) : ListAt L V x (best L x V) :=
  (best_exists L x V).choose_spec.1

theorem best_bound (h : Group L (winners L x) P x) {f : α → ℝ} (ord : OrderOn L P x k f)
    (sel : (V ∩ (winners L x \ P)).card = 1) :
    (V ∩ P.erase k).card ≤ 3*(best L x V).card + 3*(V ∩ (P ∩ repeated L x)).card + 2 := by
  obtain ⟨_,e⟩ := card_eq_one.mp sel
  obtain ⟨D,s,b⟩ := list_exists h ord e
  have l : D.card ≤ (best L x V).card := (best_exists L x V).choose_spec.2 D s
  omega

end
end Voronoi.Germ
