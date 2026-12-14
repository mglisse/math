import Voronoi.Log.Halving
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Common lists of paid steps with a single free choice
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
variable [DecidableEq α] {V : Finset α} {M : Finset ι}
variable {q h m L B R b d : ℕ} {p : Hierarchy ι β B m} {A : α × α → Finset ι}

namespace Path

/-- Waiting at a singleton does not require an additional free choice.
At a nonsingleton every continuing path is still active. -/
noncomputable def padded {W : Finset ι} (r : Rule p W 1) (b h : ℕ) :
    Stage p.traces W h B 1 b where
  stop := r.padded b h
  paid := r.bill b h
  depth := fun i _ => r.padded_le b h i
  cost := fun i _ => r.cost b h i
  next := by
    intro t U
    by_cases one : U.card = 1
    · refine ⟨{U},∅,by simp,by simp,?_⟩
      intro i _ _ eq
      change p.node t i = U at eq
      subst U
      exact .inl (mem_singleton.mpr (Hierarchy.steady (Nat.le_succ t) one))
    obtain ⟨C,D,c,d,step⟩ := r.branches (r.stop b h) t U
    refine ⟨C,D,c,d,?_⟩
    intro i hi move loc
    have active : t < r.stop b h i := by
      by_contra! done
      by_cases endAt : (p.node (r.stop b h i) i).card = 1
      · change p.node t i = U at loc
        exact one (by rw [← loc,Hierarchy.steady done endAt,endAt])
      · rw [Rule.padded,if_neg endAt] at move
        omega
    rcases step i hi active loc with a|⟨a,g⟩
    · exact .inl a
    · exact .inr ⟨a,active,g⟩

theorem records (r : ∀ e, Rule p (A e) 1) (height : p.S.card ≤ m^h)
    (active : ∀ e, A e ⊆ M)
    (test : ∀ i ∈ M, ∀ d, 1 < (p.node d i).card →
      ∀ T : Finset ℕ, T.card = b → T ⊆ range d → Sparse V (Records r i d T) q L) :
    Nonempty (Program V A p.traces (α → α → Prop) q h (h^b*L) B 1 b) := by
  refine Sparse.program (fun e => padded (r e) b h) ?_
  intro u
  by_cases used : ∃ x y, Live (fun e => (r e).stage b h) u x y
  case neg => exact Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨a,c,g⟩ := used
  obtain ⟨i,hi,eq,big,_⟩ := records_live r height g
  let D := (range h).powerset.filter fun T => T.card = b ∧ T ⊆ range u.1
  have bd : D.card ≤ h^b := by
    have sub : D ⊆ powersetCard b (range h) := by
      intro T ht
      obtain ⟨sub,size,_⟩ := mem_filter.mp ht
      exact mem_powersetCard.mpr ⟨mem_powerset.mp sub,size⟩
    refine (card_le_card sub).trans ?_
    rw [card_powersetCard,card_range]
    exact Nat.choose_le_pow _ _
  refine Sparse.codes D (Records r i u.1) bd ?_ ?_
  · intro x y e
    obtain ⟨j,_,f,_,T,ht,t,sub,v⟩ := records_live r height e
    exact ⟨T,mem_filter.mpr ⟨ht,t,sub⟩,v.transfer (congrArg Prod.snd (eq.symm.trans f)) sub⟩
  · intro T ht
    obtain ⟨_,t,sub⟩ := mem_filter.mp ht
    exact test i (active (a,c) hi) _ big T t sub

section Ordered

variable [LinearOrder β] {p : Hierarchy ι β B m} {f : ι → β}

theorem ordered_program (v : Ordered.Valid p)
    (adapted : Budget.Adapted p M f h) (active : ∀ e, A e ⊆ M)
    (test : ∀ a : Blocks β b, Sparse V (a.record A f) q L) :
    Nonempty (Program V A p.traces (α → α → Prop) q h (h^b*L) B 1 b) := by
  refine records (fun e => Ordered.rule v (A e)) adapted.height active ?_
  intro i _ d _ T size _
  let a : Blocks β b :=
    { piece := fun j => Ordered.block p i (steps T size j)
      apart := fun _ _ e => Ordered.separated p i ((steps T size).strictMono e) }
  refine (test a).mono ?_
  intro x y g t
  obtain ⟨j,hj,w⟩ := g.2 _ (step_mem T size t)
  exact ⟨j,hj,adapted.agrees j (active _ hj) ▸ w⟩

end Ordered

end Path

end Voronoi.Log
