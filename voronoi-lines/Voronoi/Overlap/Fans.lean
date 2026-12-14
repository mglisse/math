import Voronoi.Overlap.Extend
import Voronoi.Overlap.Words

/-!
# Drawing one set with all its reference edges
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : ι → Measure β h}
variable {P : ι → α → α → Prop}
variable {D : Data α ι h}

/-- A union bound over the subsets of one test. Each bad layer
already fails on at most four of its edges. -/
theorem obtain_drawing (g : Good D v w E k) (s : T ⊆ E) (small : T.card ≤ 54)
    (many : 2^54*k < U.card) : ∃ i ∈ U, ∃ z, Drawing D v w T i z := by
  let L := T.powerset.filter (fun S => S.card ≤ 4)
  let B (S : Finset α) := U.filter
    (fun i => ¬ ∃ z, Realizes D S i z ∧ Nested v S z ∧ Nested w S z)
  have size (S) (m : S ∈ L) : (B S).card ≤ k := by
    obtain ⟨sub,bd⟩ := mem_filter.mp m
    by_contra! h
    obtain ⟨i,u,z,t⟩ := g S ((mem_powerset.mp sub).trans s) bd _ h
    exact (mem_filter.mp u).2 ⟨z,t⟩
  have cap : L.card ≤ 2^54 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) small
  have d := (Storage.union_card_le L B size).trans_lt
    ((Nat.mul_le_mul_right _ cap).trans_lt many)
  obtain ⟨i,m,b⟩ := exists_mem_notMem_of_card_lt_card d
  refine ⟨i,m,Local.draw ?_⟩
  intro S sub bd
  by_contra q
  exact b (mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr sub,bd⟩,
    mem_filter.mpr ⟨m,q⟩⟩)

def edges (D : Data α ι h) (i : ι) (A : β → Four α) (x : β) : Window :=
  ⟨D.p i (A x).1,D.p i (A x).2⟩

def measure (D : Data α ι h) (A B : β → Four α) (i : ι) : Measure β h where
  L := edges D i A
  R := edges D i B
  cuts := D.A i
  rank := Ordered.rank (D.A i)
  bound := fun _ hx => (Ordered.rank_lt hx).trans_le (D.size i)
  strict := fun _ hx _ hy a => (Ordered.rank_order hx hy).mpr a
  left _ := ⟨D.mem _ _,D.mem _ _⟩
  right _ := ⟨D.mem _ _,D.mem _ _⟩

def fans (S : Finset α) (v : α → β) (A : β → Four α) :=
  S.biUnion fun e => (A (v e)).list

def Spanned (D : Data α ι h) (E : Finset α) (v : α → β)
    (S : Finset α) (W : Finset ι) (A : β → Four α) :=
  ∀ e ∈ S, Span D v E e (A (v e)) W

variable {A B : β → Four α}

theorem fans_card : (fans S v A).card ≤ S.card*4 :=
  Storage.union_card_le _ _ (fun _ _ => Four.card _)

theorem Spanned.sub (a : Spanned D E v F W A) (s : S ⊆ F) : fans S v A ⊆ E :=
  biUnion_subset.mpr fun _ m => (a _ (s m)).sub

theorem Spanned.braced (a : Spanned D E v F W A) (s : S ⊆ F) (sub : S ⊆ T)
    (fs : fans S v A ⊆ T) (mi : i ∈ W) (p : Drawing D v w T i z) :
    Braced v (edges D i A) S T z := by
  have ok (e) (m : e ∈ S) : (A (v e)).inside T := by
    let l := A (v e)
    have t : l.list ⊆ T := fun _ h => fs (mem_biUnion.mpr ⟨e,m,h⟩)
    exact ⟨t l.mem.1,t l.mem.2.1,t l.mem.2.2.1,t l.mem.2.2.2⟩
  refine ⟨p.left,?_,?_,?_⟩
  · intro e me
    obtain ⟨a₁,a₂,a₃,a₄⟩ := ok e me
    obtain ⟨l,u,g,h⟩ := (a _ (s me)).order _ mi
    exact ⟨(p.cut a₁ a₂ l).2.trans_lt (p.lt a₂ (sub me) u),
      (p.lt (sub me) a₃ g).trans_le (p.cut a₃ a₄ h).1⟩
  · intro e me
    obtain ⟨a₁,a₂,_⟩ := ok e me
    have r := a _ (s me)
    exact ⟨_,a₁,(r.outer _ (Four.mem _).1).2,(p.cut a₁ a₂ (r.order _ mi).1).1⟩
  · intro e me
    obtain ⟨_,_,a₃,a₄⟩ := ok e me
    have r := a _ (s me)
    exact ⟨_,a₄,(r.outer _ (Four.mem _).2.2.2).2,(p.cut a₃ a₄ (r.order _ mi).2.2.2).2⟩

end
end Voronoi.Log.Cut.Overlap
