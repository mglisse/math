import Voronoi.Switches.Faces

/-!
# At most three switches per set of three or four labels
-/

namespace Voronoi.Switches

open Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {L B : β → Site R3} {S T : Finset β} {p q : R3}
variable {P : α → Polynomial ℝ} {i k l : α} {j : Fin m}

variable {W : Word P r} {G : Grid W m} {u v : Index m r}

/-- The pair of polynomials is unordered. The index of the left vertical line
and this unordered pair can be read from either set of labels. -/
def Same (G : Grid W m) (u v : Index m r) :=
  u.1 = v.1 ∧ ∀ x : α, (x = W.start u ∨ x = G.other u) ↔ (x = W.start v ∨ x = G.other v)

theorem of_three (e : G.three u = G.three v) : Same G u v := by
  constructor
  · have a : Sum.inl u.1.castSucc ∈ G.three v := by rw [← e]; simp [Grid.three,tri]
    simpa [Grid.three,tri] using a
  intro x
  have a : Sum.inr x ∈ G.three u ↔ Sum.inr x ∈ G.three v := e ▸ Iff.rfl
  simpa [Grid.three,tri] using a

theorem read_left (e : G.four u = G.four v) : v.1 ≤ u.1 := by
  have a : Sum.inl u.1.castSucc ∈ G.four v := by rw [← e]; simp [Grid.four,quad,group]
  simp [Grid.four,quad,group] at a
  rcases a with h|h
  · exact h.ge
  have h' : u.1.val = v.1.val+1 := congrArg Fin.val h
  exact Nat.le_of_succ_le (Nat.le_of_eq h'.symm)

theorem of_four (e : G.four u = G.four v) : Same G u v := by
  refine ⟨le_antisymm (read_left e.symm) (read_left e),fun x => ?_⟩
  have a : Sum.inr x ∈ G.four u ↔ Sum.inr x ∈ G.four v := e ▸ Iff.rfl
  simpa [Grid.four,quad,group,or_comm] using a

theorem Same.root (e : Same G u v) :
    G.root v ∈ (P (W.start u) - P (G.other u)).roots.toFinset := by
  have distinct : P (W.start u) ≠ P (G.other u) := by
    intro eq
    have h := W.least u.2.castSucc _ (G.diff u)
    change (P (W.start u)).eval _ < (P (G.other u)).eval _ at h
    rw [eq] at h
    exact h.false
  have common (x : α) (h : x = W.start u ∨ x = G.other u) :
      (P x).eval (G.root v) = (P (G.other v)).eval (G.root v) := by
    rcases (e.2 x).mp h with rfl|rfl
    · exact G.eq v
    rfl
  rw [Multiset.mem_toFinset,Polynomial.mem_roots (sub_ne_zero.mpr distinct),
    Polynomial.IsRoot,Polynomial.eval_sub,sub_eq_zero]
  exact (common _ (.inl rfl)).trans (common _ (.inr rfl)).symm

theorem Grid.size (G : Grid W m) {γ : Type} [DecidableEq γ] (f : Index m r → γ)
    (read : ∀ {u v}, f u = f v → Same G u v) :
    m*r ≤ 3*(Finset.univ.image f).card := by
  have card : (Finset.univ : Finset (Index m r)).card = m*r := by simp [Index]
  rw [← card]
  refine Finset.card_le_mul_card_image _ _ ?_
  intro b hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
  let D := P (W.start i) - P (G.other i)
  have degree : D.natDegree ≤ 3 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (W.degree _) (W.degree _))
  refine le_trans (b:=D.roots.toFinset.card) (Finset.card_le_card_of_injOn G.root ?_ ?_)
    ((Multiset.toFinset_card_le _).trans (D.card_roots'.trans degree))
  · intro j hj
    exact (read (Finset.mem_filter.mp hj).2.symm).root
  intro j hj k hk t
  have e := read ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
  exact Prod.ext e.1 (W.unique (G.whereR j) (t.symm ▸ G.whereR k))

theorem Grid.injective (G : Grid W m) : Function.Injective G.vertex := by
  intro u v e
  have h : G.four u = G.four v :=
    (G.win u).unique (e.symm ▸ G.win v : Exact G.L (G.four v) (G.vertex u))
  exact Prod.ext (of_four h).1 (W.unique (G.whereV u) (e.symm ▸ G.whereV v))

end
end Voronoi.Switches
