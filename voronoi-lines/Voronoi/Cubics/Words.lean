import Voronoi.Cubics.Barrier

/-!
# Every strict word of cubic minimizers occurs on adjacent vertical bisectors
-/

namespace Voronoi.Cubics

open Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n : ℕ} {a b c d t u v w x y z r R ε : ℝ}

def before (i : Fin n) : Fin (n+2) := i.castSucc.castSucc
def center (i : Fin n) : Fin (n+2) := i.succ.castSucc
def after (i : Fin n) : Fin (n+2) := i.succ.succ

theorem before_lt (i : Fin n) : before i < center i :=
  show i.val < i.val+1 from Nat.lt_succ_self _

theorem center_lt (i : Fin n) : center i < after i :=
  show i.val+1 < i.val+1+1 from Nat.lt_succ_self _

variable {arg : Fin (n+2) → ℝ} {choice : Fin (n+2) → α}

theorem distinct_intervals
    (inc : StrictMono arg)
    (diff : ∀ i j, i.val+1 = j.val → choice i ≠ choice j)
    (i j : Fin n)
    (eq : choice (center i) = choice (center j))
    (p : z ∈ Ioo (arg (before i)) (arg (after i)))
    (q : z ∈ Ioo (arg (before j)) (arg (after j))) : i = j := by
  have a : ∀ (i j : Fin n), choice (center i) = choice (center j) →
      arg (before j) < arg (after i) → j.val ≤ i.val := by
    intro i j e h
    have d : i.val+1+1 ≠ j.val+1 := fun r => diff _ _ r e
    have lt : j.val < i.val+1+1 :=
      show before j < after i from inc.lt_iff_lt.mp h
    omega
  exact Fin.ext ((a j i eq.symm (p.1.trans q.2)).antisymm (a i j eq (q.1.trans p.2)))

theorem group_card (j : Fin m) (i : α) : (group j i).card = 3 := by
  simp [group,axis_ne j]

variable [Fintype α]

/-- Every sample other than the two ends yields a different three-winner
feature for every adjacent pair. The final input is generic. -/
theorem realize {P : α → Polynomial ℝ}
    (deg : ∀ i, (P i).natDegree ≤ 3) (inc : StrictMono arg)
    (diff : ∀ i j, i.val+1 = j.val → choice i ≠ choice j)
    (least : ∀ i, LeastAt P (choice i) (arg i)) (m : ℕ) :
    ∃ B : Label m α → Site R3, Generic B ∧
      ∃ f : Fin m × Fin n → Cell B, Function.Injective f ∧ ∀ i, (f i).labels.card = 3 := by
  choose bound bd using fun i : Fin n =>
    get_bound P (arg (before i)) (arg (after i))
  let T (a : Fin m × Fin n) := group a.1 (choice (center a.2))
  let V (ε : ℝ) (a : Fin m × Fin n) :=
    box ε a.1.val (bound a.2) (arg (before a.2)) (arg (after a.2))
  have p : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a, Protected (family m P ε) (T a) (V ε a) := by
    refine eventually_all.mpr ?_
    rintro ⟨j,i⟩
    exact protect deg (bd i) (least (before i)) (least (center i)) (least (after i))
      (inc (before_lt i)) (inc (center_lt i))
      (diff (before i) (center i) rfl).symm (diff (center i) (after i) rfl) j
  obtain ⟨ε,h⟩ := p.exists
  have unique : ∀ i j, T i = T j → (V ε i ∩ V ε j).Nonempty → i = j := by
    rintro ⟨j,i⟩ ⟨l,k⟩ e ⟨p,hp,hq⟩
    obtain ⟨jl,ik⟩ := group_eq e
    exact Prod.ext jl (distinct_intervals inc diff i k ik hp.2.2 hq.2.2)
  obtain ⟨B,g,f,inj,e⟩ := protected_family h unique
  exact ⟨B,g,f,inj,fun i => by rw [e]; exact group_card _ _⟩

theorem count {P : α → Polynomial ℝ}
    (deg : ∀ i, (P i).natDegree ≤ 3) (inc : StrictMono arg)
    (diff : ∀ i j, i.val+1 = j.val → choice i ≠ choice j)
    (least : ∀ i, LeastAt P (choice i) (arg i)) (m : ℕ) :
    ∃ B : Label m α → Site R3, Generic B ∧ m*n ≤ (features B).ncard := by
  obtain ⟨B,g,f,inj,_⟩ := realize deg inc diff least m
  refine ⟨B,g,?_⟩
  rw [card_features]
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f inj

end
end Voronoi.Cubics
