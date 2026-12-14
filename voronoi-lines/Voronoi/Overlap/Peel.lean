import Voronoi.Overlap.Batches

/-!
# An orientation with at most an iterated logarithmic power per label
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

/-- The subgraph bound applies in particular when we have deleted
every edge meeting some earlier vertex. -/
theorem first_small (v : α → β) (n : ℕ) (a : E.Nonempty)
    (big : ∀ y ∈ E.image v, 2*n < (star E v y).card) :
    (2*n) * (E.image v).card < E.card := by
  rw [fiber_card E v _ (Subset.rfl : E.image v ⊆ E.image v)]
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_lt_sum_of_nonempty (a.image v) big

theorem cheap (a : Thin v w E n) (p : E.Nonempty) :
    (∃ y ∈ E.image v, (star E v y).card ≤ 2*n) ∨
    (∃ z ∈ E.image w, (star E w z).card ≤ 2*n) := by
  by_contra! h
  have x := first_small v n p h.1
  have y := first_small w n p h.2
  unfold Thin mass at a
  rw [mul_add] at a
  rw [mul_assoc] at x y
  omega

theorem charge_left {y : β} (le : (star E v y).card ≤ n)
    (r : Charged (E \ star E v y) v w n) : Charged E v w n := by
  obtain ⟨L,R,l,z,u⟩ := r
  refine ⟨fun x => if x = y then star E v y else L x,R,?_,z,?_⟩
  · intro x
    dsimp only
    split
    · exact le
    · exact l _
  · intro e me
    dsimp only
    by_cases q : v e = y
    · exact .inl (by rw [if_pos q]; exact mem_filter.mpr ⟨me,q⟩)
    rw [if_neg q]
    exact u _ (mem_sdiff.mpr ⟨me,fun g => q (mem_filter.mp g).2⟩)

theorem switch (a : Charged E v w n) : Charged E w v n := by
  obtain ⟨L,R,l,z,u⟩ := a
  exact ⟨R,L,z,l,fun e m => (u _ m).symm⟩

theorem peel (a : ∀ F ⊆ E, Thin v w F n) : Charged E v w (2*n) := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases p : E.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp p]
      exact ⟨fun _ => ∅,fun _ => ∅,by simp,by simp,by simp⟩
    have u {v' : α → β} {y} (m : y ∈ E.image v') :
        Charged (E \ star E v' y) v w (2*n) :=
      ih _ (ssubset_iff_of_subset sdiff_subset |>.mpr
        (by obtain ⟨e,h,rfl⟩ := mem_image.mp m
            exact ⟨e,h,fun g => (mem_sdiff.mp g).2 (mem_filter.mpr ⟨h,rfl⟩)⟩))
        (fun _ s => a _ (s.trans sdiff_subset))
    rcases cheap (a E Subset.rfl) p with ⟨y,m,c⟩|⟨y,m,c⟩
    · exact charge_left c (u m)
    · exact switch (charge_left c (switch (u m)))

def total (b h : ℕ) := expand b (expand b (wordCost b h))

def cost (b h : ℕ) := 2 * total b h

/-- Only the length parameter h of the binary representation of
a cut rank varies. For fixed layer count the cost is polynomial
in its logarithm. -/
theorem all_orders [Fintype ι] (g : Good D v w E k) (s : SimplePair v w E)
    (big : layers k ≤ Fintype.card ι) :
    Thin v w E (total (Fintype.card ι) h) := by
  refine gather D v w E univ ?_
  intro F sub U _ c A fit
  rw [card_univ] at c
  apply Thin.flip
  refine gather D w v F U ?_
  intro S sl W wl a B best
  apply Thin.flip
  refine spanned_count (A:=A) (B:=B) g s (sl.trans sub) ?_ ?_ (enough big c a)
  · exact fun _ m => (fit _ (sl m)).restrict wl
  · intro e me
    obtain ⟨r,t⟩ := best _ me
    exact ⟨fun _ m => ⟨sub (r _ m).1,(r _ m).2⟩,t⟩

theorem orient [Fintype ι] (g : Good D v w E k) (s : SimplePair v w E)
    (big : layers k ≤ Fintype.card ι) :
    Charged E v w (cost (Fintype.card ι) h) :=
  peel fun _ sub => all_orders (fun _ t => g _ (t.trans sub)) (restricted s sub) big

end
end Voronoi.Log.Cut.Overlap
