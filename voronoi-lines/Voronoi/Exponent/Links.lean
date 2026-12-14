import Voronoi.Exponent.CloseBudget

/-!
# Using two roles in either short-arc test

The separated test uses an edge list. For the close test put both
roles on a single vertex set, with the corresponding symmetric graph.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type*} {A : α → Site E} {B : β → Site E}
variable {s : Scale E} {O U W X : E} {V : Finset ι} {l : ι → α} {m : ι → β}
variable {σ : ℝ} {a : ℕ → ℝ} {n : ℕ} {i : α} {j : β}

def Link (V : Finset ι) (l : ι → α) (m : ι → β) (x y : α ⊕ β) : Prop :=
  ∃ z ∈ V, (x = .inl (l z) ∧ y = .inr (m z)) ∨ (x = .inr (m z) ∧ y = .inl (l z))

theorem link_simple (V : Finset ι) (l : ι → α) (m : ι → β) :
    Layers.Simple (Link V l m) := by
  constructor
  · rintro x y ⟨z,hz,h|h⟩
    · exact ⟨z,hz,.inr h.symm⟩
    · exact ⟨z,hz,.inl h.symm⟩
  · rintro x ⟨z,_,⟨rfl,h⟩|⟨rfl,h⟩⟩ <;> cases h

theorem PairWin.swap {S : α → Site E} {T : Finset α} {k : α}
    (p : PairWin s S T i k X) : PairWin s S T k i X := by
  refine ⟨p.equal.symm,fun w hw a b => ?_⟩
  rw [p.equal]
  exact p.strict _ hw b a

variable [Fintype α] [Fintype β]

theorem Both.join (p : Both s A B i j X) :
    PairWin s (Sum.elim A B) Finset.univ (.inl i) (.inr j) X := by
  refine ⟨p.tie.symm,?_⟩
  rintro (k|k) _ a b
  · exact p.left k (fun e => a (congrArg Sum.inl e.symm))
  · exact (p.right k (fun e => b (congrArg Sum.inr e.symm))).trans_eq p.tie.symm

theorem BipartiteWins.active (p : BipartiteWins s O U W A B V l m n σ a) :
    Layers.Active (Link V l m) Finset.univ := by
  rintro (i|j) _
  · obtain ⟨z,hz,rfl⟩ := p.usedLeft i
    exact ⟨.inr (m z),Finset.mem_univ _,z,hz,.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨z,hz,rfl⟩ := p.usedRight j
    exact ⟨.inl (l z),Finset.mem_univ _,z,hz,.inr ⟨rfl,rfl⟩⟩

theorem BipartiteWins.join (p : BipartiteWins s O U W A B V l m n σ a) :
    ArcWins s O U W (Sum.elim A B) Finset.univ (Link V l m) n σ a := by
  constructor
  · rintro x _ y _ ⟨z,hz,h⟩
    obtain ⟨X,loc,win⟩ := p.start _ hz
    refine ⟨X,loc,?_⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact win.join
    · exact win.join.swap
  · rintro k hk x _ y _ ⟨z,hz,h⟩
    obtain ⟨X,loc,win⟩ := p.later _ hk _ hz
    refine ⟨X,loc,?_⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact win.join
    · exact win.join.swap

end Voronoi.Exponent.Local
