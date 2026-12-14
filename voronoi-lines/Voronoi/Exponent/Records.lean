import Voronoi.Exponent.Sparse
import Voronoi.Exponent.UniformTrees

/-!
# Common records before a stopping node

Given b interior steps of one pair, record their depths. At any
fixed node this costs at most 2^h codes. This passage is shared by
spatial and ordered stages and does not depend on the geometry.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {α β ι : Type} [DecidableEq α] {V : Finset α} {M : Finset ι}
variable {q h m L B R b d : ℕ} {p : Hierarchy ι β B m} {A : α × α → Finset ι}

/-- The references i and d fix the whole path. Another pair needs
one occurrence at the node and interior moves along this same path. -/
def Records (r : ∀ e, Rule p (A e) R) (i : ι) (d : ℕ) (T : Finset ℕ) (x y : α) : Prop :=
  (∃ j ∈ A (x,y), p.node d i = p.node d j) ∧
  ∀ t ∈ T, (r (x,y)).interior (p.node t i) (p.node (t+1) i)

omit [DecidableEq α] in
theorem records_live (r : ∀ e, Rule p (A e) R) (height : p.S.card ≤ m^h)
    {x y : α} {u : ℕ × Finset β} (live : Live (fun e => (r e).stage b h) u x y) :
    ∃ j ∈ A (x,y), u = (u.1,p.node u.1 j) ∧ 1 < (p.node u.1 j).card ∧
      ∃ T ∈ (range h).powerset, T.card = b ∧ T ⊆ range u.1 ∧ Records r j u.1 T x y := by
  obtain ⟨j,hj,lt,eq⟩ := live
  change (r (x,y)).padded b h j < h at lt
  change ((r (x,y)).padded b h j,p.node ((r (x,y)).padded b h j) j) = u at eq
  obtain ⟨stop,big⟩ := (r _).record lt
  subst u
  simp only [stop]
  obtain ⟨c,hit⟩ := (r (x,y)).early height big
  have sub : (r (x,y)).history ((r (x,y)).stop b h j) j ⊆
      range ((r (x,y)).stop b h j) := filter_subset _ _
  exact ⟨j,hj,rfl,big,_,mem_powerset.mpr (sub.trans
    (range_mono ((r (x,y)).depth b h j))),c,sub,⟨j,hj,rfl⟩,fun t ht => (hit t ht).2⟩

omit [DecidableEq α] in
theorem Records.transfer {r : ∀ e, Rule p (A e) R} {i j : ι} {T : Finset ℕ} {x y : α}
    (g : Records r j d T x y) (same : p.node d i = p.node d j) (sub : T ⊆ range d) :
    Records r i d T x y := by
  obtain ⟨⟨k,hk,eq⟩,hit⟩ := g
  refine ⟨⟨k,hk,same.trans eq⟩,?_⟩
  intro t ht
  have lt := mem_range.mp (sub ht)
  rw [p.earlier lt.le same,p.earlier lt same]
  exact hit t ht

theorem records_program (r : ∀ e, Rule p (A e) R) (height : p.S.card ≤ m^h)
    (active : ∀ e, A e ⊆ M)
    (test : ∀ i ∈ M, ∀ d, 1 < (p.node d i).card →
      ∀ T : Finset ℕ, T.card = b → T ⊆ range d → Sparse V (Records r i d T) q L) :
    Nonempty (Program V A p.traces (α → α → Prop) q h (2^h*L) B (R+1) b) := by
  refine Sparse.program (fun e => (r e).stage b h) ?_
  intro u
  by_cases used : ∃ x y, Live (fun e => (r e).stage b h) u x y
  case neg => exact Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨a,c,g⟩ := used
  obtain ⟨i,hi,eq,big,_⟩ := records_live r height g
  let D := (range h).powerset.filter fun T => T.card = b ∧ T ⊆ range u.1
  have bd : D.card ≤ 2^h := (card_filter_le _ _).trans_eq (by rw [card_powerset,card_range])
  refine Sparse.codes D (Records r i u.1) bd ?_ ?_
  · intro x y e
    obtain ⟨j,_,f,_,T,ht,t,sub,v⟩ := records_live r height e
    exact ⟨T,mem_filter.mpr ⟨ht,t,sub⟩,v.transfer (congrArg Prod.snd (eq.symm.trans f)) sub⟩
  · intro T ht
    obtain ⟨_,t,sub⟩ := mem_filter.mp ht
    exact test i (active (a,c) hi) _ big T t sub

/-- The order on step numbers can be reversed for spatial scales. -/
noncomputable def steps (T : Finset ℕ) (size : T.card = b) : Fin b ↪o ℕ :=
  T.orderEmbOfFin size

theorem step_mem (T : Finset ℕ) (size : T.card = b) (t : Fin b) : steps T size t ∈ T :=
  orderEmbOfFin_mem T size t

end Voronoi.Exponent.Count
