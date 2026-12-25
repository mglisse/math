import Voronoi.PathEvents.Budget

/-!
# Path witnesses for pairs at disjoint visits
-/

namespace Voronoi.PathEvents

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {ι κ α : Type} [LinearOrder ι] [LinearOrder κ]
variable {T U : Finset ι} {B : α × α → Finset ι} {D : α × α → Finset κ}
variable {v : ι → κ} {m n h : ℕ}

open Exponent.Count Branches

variable [Fintype α] [LinearOrder α] [Nonempty κ]
variable {γ : Type} [PartialOrder γ] {p q : ι → γ} {w : γ → ℕ}
variable {g : ι → Finset α} {l : ι → ι} {u : κ → γ}

theorem visits (o : Traversal w) (t : Times p q w l) (y : Spans.Visits g l B)
    (ord : StrictMono (w ∘ u)) (ends : ∀ i, u (v i) = q i)
    (h : Budget D m n) (located : ∀ e i, i ∈ B e →
      ∃ z ∈ D e, p i ≤ u z ∧ u z ≤ q i) : Budget B (2*m) (2*n) := by
  choose! r a b using located
  have cmp (i) : (w ∘ u) (v i) = w (q i) := congrArg w (ends i)
  refine budget (v:=v) h ?_ r ?_ a
  · intro i j m
    apply ord.le_iff_le.mp
    rw [cmp,cmp]
    exact t.ordered m
  intro e
  constructor
  · intro i s
    apply ord.le_iff_le.mp
    rw [cmp]
    exact o.mono (b _ _ s).2
  intro i s j d f
  apply ord.lt_iff_lt.mp
  rw [cmp]
  exact (t.before (y.apart e s d f)).trans_le (o.mono (b _ _ d).1)

end
end Voronoi.PathEvents
