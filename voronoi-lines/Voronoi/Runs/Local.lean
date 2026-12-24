import Voronoi.Runs.Delete

/-!
# A local count is needed only for triples without a given interval
-/

namespace Voronoi.Runs

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α β ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {b n D K L : ℕ}

open Voronoi.Exponent.Storage

variable {g r s : Book α ι} {M : Finset (Finset α)} {p : Finset α → ι}
variable {t : ι} {S : Finset α}

def Book.join (r s : Book α ι) : Book α ι :=
  ⟨r.rows ∪ s.rows, fun t x => r.out t x ∪ s.out t x⟩

def Book.sub (r s : Book α ι) : Prop :=
  r.rows ⊆ s.rows ∧ ∀ t x, r.out t x ⊆ s.out t x

theorem Book.left (r s : Book α ι) : r.sub (r.join s) :=
  ⟨subset_union_left,fun _ _ => subset_union_left⟩

theorem Book.right (r s : Book α ι) : s.sub (r.join s) :=
  ⟨subset_union_right,fun _ _ => subset_union_right⟩

theorem Book.sub.use (h : r.sub s) {e : ι × α × α} (z : r.active t e) :
    s.active t e :=
  ⟨z.1,fun u l m => h.2 u _ (z.2 u l m)⟩

theorem Book.sub.offers (h : r.sub s) {x y : α} (z : r.offers t x y) :
    s.offers t x y := by
  obtain ⟨e,m,q⟩ := z
  obtain ⟨w,z⟩ := mem_filter.mp m
  exact ⟨e,mem_filter.mpr ⟨h.1 w,z.imp_right h.use⟩,q⟩

theorem Book.sub.useful (h : r.sub s) (a : (r.useful S t).Nonempty) :
    (s.useful S t).Nonempty := by
  obtain ⟨e,m⟩ := a
  obtain ⟨w,z,d⟩ := mem_filter.mp m
  exact ⟨e,mem_filter.mpr ⟨h.1 w,h.use z,d⟩⟩

/-- Only triples without any useful interval in g need a local bound.
C can contain a row for each different pair in the subfamily. -/
def Local (g : Book α ι) (M : Finset (Finset α)) (p : Finset α → ι) (L : ℕ) : Prop :=
  ∀ t U, U ⊆ M → (∀ S ∈ U, p S = t ∧ ¬(g.useful S t).Nonempty) →
    ∀ C : Finset (ι × α × α), (∀ S ∈ U, Covers C S) → U.card ≤ C.card * L

theorem provided (h : ∀ S ∈ M, (g.useful S (p S)).Nonempty) : Local g M p 0 := by
  intro t U sub only C _
  have e : U = ∅ := eq_empty_iff_forall_notMem.mpr fun S a => by
    obtain ⟨z,w⟩ := only S a
    exact w (z ▸ h S (sub a))
  simp [e]

variable [Fintype ι]

theorem local_count (inc : g.sub r) (lim : r.degree D)
    (three : ∀ S ∈ M, S.card = 3) (cov : ∀ S ∈ M, Covers (r.here (p S)) S)
    (price : Local g M p L) : M.card ≤ r.rows.card * (3 * D + L) := by
  let U := M \ r.decode
  have b : U.card ≤ r.rows.card * L := by
    rw [card_eq_sum_card_fiberwise (s:=U) (t:=univ) (f:=p) (fun _ _ => mem_univ _),
      card_eq_sum_card_fiberwise (s:=r.rows) (t:=univ) (f:=Prod.fst) (fun _ _ => mem_univ _),
      sum_mul]
    refine sum_le_sum fun t _ => price t _ (fun S a => (mem_sdiff.mp
      (mem_filter.mp a).1).1) ?_ _ ?_
    · intro S a
      obtain ⟨u,z⟩ := mem_filter.mp a
      obtain ⟨m,h⟩ := mem_sdiff.mp u
      subst t
      exact ⟨rfl,fun w => h (delete (three S m) (cov S m) (inc.useful w))⟩
    · intro S a
      obtain ⟨u,z⟩ := mem_filter.mp a
      obtain ⟨m,h⟩ := mem_sdiff.mp u
      subst t
      exact all_bought (three S m) (cov S m) h
  have c : M ⊆ r.decode ∪ U := by
    intro S h
    exact mem_union.mpr ((em (S ∈ r.decode)).imp_right fun v => mem_sdiff.mpr ⟨h,v⟩)
  rw [mul_add]
  exact (card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add (decode_size lim) b))

variable [Fintype α]

def AllPairs (g : Book α ι) (M : Finset (Finset α)) (p : Finset α → ι)
    (B : α × α → Finset ι) : Prop :=
  ∀ S ∈ M, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    g.offers (p S) x y ∨ p S ∈ B (x,y) ∨ p S ∈ B (y,x)

theorem triples (lim : g.degree D) (three : ∀ S ∈ M, S.card = 3)
    (cov : AllPairs g M p B) (price : Local g M p L)
    (h : Rounding.Budget B n K) (hn : 0 < n) :
    M.card ≤ (g.rows.card + 16 * n) * (3 * (D + 8 * Rounding.scale K) + L) := by
  obtain ⟨s,a,b,c⟩ := simultaneous h hn
  have l : (g.join s).degree (D + 8 * Rounding.scale K) :=
    fun t x => (card_union_le _ _).trans (Nat.add_le_add (lim t x) (b t x))
  have all : ∀ S ∈ M, Covers ((g.join s).here (p S)) S := by
    intro S m x u y v z
    rcases cov S m x u y v z with f|f|f
    · exact (g.left s).offers f
    · exact (g.right s).offers (c _ _ _ f)
    · obtain ⟨e,j,d⟩ := (g.right s).offers (c _ _ _ f)
      exact ⟨e,j,d.symm⟩
  exact (local_count (g.left s) l three all price).trans
    (Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add_left a _)))

/-- The repetition test with names suffices for arbitrary blocks of triples. -/
theorem named {A : β × β → Finset ι} {E : Finset (β × β)} {f : β → α} {h : ℕ}
    (size : Fintype.card ι ≤ 2^h) (q : 2 ≤ b) (l : DisjointRuns f E A)
    (test : ∀ F ⊆ E, Many F A b → Cheap (F.image (edge f)) K)
    (hn : 0 < factor b h * E.card) (lim : g.degree D) (three : ∀ S ∈ M, S.card = 3)
    (cov : AllPairs g M p (demands f E A)) (price : Local g M p L) :
    M.card ≤ (g.rows.card + 16 * (factor b h * E.card)) *
      (3 * (D + 8 * Rounding.scale (factor b h * K)) + L) :=
  triples lim three cov price (budget size (by omega : 0 < b) (erase l q test)) hn

end
end Voronoi.Runs
