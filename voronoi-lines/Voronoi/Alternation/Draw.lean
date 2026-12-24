import Voronoi.Alternation.Length
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Union bound over all small subsets of the test with its reference edges
-/

namespace Voronoi.Alternation

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {v w : α → β} {p : α → ℝ} {B : Measure β h}
variable {U W : Finset ι} {N : ℕ}

open Exponent Exponent.Count
variable {X : ι → Measure β h} {D : Data α ι h}

/-- Only subsets of at most four edges enter the consistency test. -/
theorem tests_card (small : T.card ≤ N) :
    (T.powerset.filter (fun S => S.card ≤ 4)).card ≤ 5*(N+1)^4 := by
  let F (d : ℕ) := T.powersetCard d
  have cap (d) (m : d ∈ range 5) : (F d).card ≤ (N+1)^4 := by
    rw [show F d = T.powersetCard d from rfl, card_powersetCard]
    apply (Nat.choose_le_pow T.card d).trans
    apply (Nat.pow_le_pow_left (small.trans (Nat.le_succ N)) d).trans
    exact Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.le_of_lt_succ (mem_range.mp m))
  have b := Storage.union_card_le (range 5) F cap
  rw [card_range] at b
  apply le_trans (card_le_card ?_) b
  intro S m
  obtain ⟨s,u⟩ := mem_filter.mp m
  exact mem_biUnion.mpr ⟨S.card, mem_range.mpr (Nat.lt_succ_of_le u),
    mem_powersetCard.mpr ⟨mem_powerset.mp s,rfl⟩⟩

theorem drawing (g : Good D v w E k) (s : T ⊆ E) (small : T.card ≤ N)
    (many : 5*(N+1)^4*k < U.card) : ∃ i ∈ U, ∃ z, Drawing D v w T i z := by
  let L := T.powerset.filter (fun S => S.card ≤ 4)
  let B (S : Finset α) := U.filter
    (fun i => ¬ ∃ z, Realizes D S i z ∧ Nested v S z ∧ Nested w S z)
  have size (S) (m : S ∈ L) : (B S).card ≤ k := by
    obtain ⟨sub,bd⟩ := mem_filter.mp m
    by_contra! h
    obtain ⟨i,u,z,t⟩ := g S ((mem_powerset.mp sub).trans s) bd _ h
    exact (mem_filter.mp u).2 ⟨z,t⟩
  have cap : L.card ≤ 5*(N+1)^4 := tests_card small
  have d := (Storage.union_card_le L B size).trans_lt
    ((Nat.mul_le_mul_right _ cap).trans_lt many)
  obtain ⟨i,m,b⟩ := exists_mem_notMem_of_card_lt_card d
  refine ⟨i,m,Local.draw ?_⟩
  intro S sub bd
  by_contra q
  exact b (mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr sub,bd⟩,
    mem_filter.mpr ⟨m,q⟩⟩)

variable {A B : β → Four α}

theorem draw (g : Good D v w E k) (s : F ⊆ E) (l : Spanned D E v F W A)
    (r : Spanned D E w F W B) : Drawn (measure D A B) v w F W N (5*(9*N+1)^4*k) := by
  intro S sub small U uw big
  let T := S ∪ fans S v A ∪ fans S w B
  have st : S ⊆ T := Subset.trans subset_union_left subset_union_left
  have te : T ⊆ E :=
    union_subset (union_subset (sub.trans s) (l.sub sub)) (r.sub sub)
  have f : T.card ≤ 9*N := by
    have d := card_union_le (S ∪ fans S v A) (fans S w B)
    have h := card_union_le S (fans S v A)
    have u := fans_card (S:=S) (v:=v) (A:=A)
    have t := fans_card (S:=S) (v:=w) (A:=B)
    unfold T
    omega
  obtain ⟨i,m,z,d⟩ := drawing g te f big
  have p : Drawing D w v T i z := ⟨d.lt,d.cut,d.right,d.left⟩
  refine ⟨i,m,T,z,st,?_,l.braced sub st (Subset.trans subset_union_right subset_union_left)
    (uw m) d,r.braced sub st subset_union_right (uw m) p⟩
  intro e me f mf eq
  by_contra ne
  by_cases a : D.P i e f
  · exact (d.lt (st me) (st mf) a).ne eq
  exact (d.lt (st mf) (st me) (D.tournament.flip _ ne a)).ne eq.symm

end
end Voronoi.Alternation
