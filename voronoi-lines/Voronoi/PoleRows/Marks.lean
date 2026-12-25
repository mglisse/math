import Voronoi.PoleRows.High

/-!
# Constant cost for long observed chords with common codes
-/

namespace Voronoi.PoleRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys KeyNet PoleShift GraphCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

/-- The assumptions concern the individual edges and full three-dimensional
vectors. Consecutive rows in the test use the opposite order. -/
structure Group (S : Sample R3 (some d)) (p : Finset S.label → R3) (T : Rows S.label Z n)
    (M γ ξ : ℝ) (E : Finset Z) : Prop where
  low : ∀ e ∈ E, ∀ i, Narrow S M p T e i
  far : ∀ e ∈ E, ∀ i, 4*γ ≤ ‖S.Q (T.X i e) (T.l e).1-S.Q (T.X i e) (T.l e).2‖
  near : ∀ e ∈ E, ∀ i, ∀ f ∈ E, ∀ j, Mark S p T M ξ (center S p T e i)
    (S.Q (T.X i e) (T.l e).1) (S.Q (T.X i e) (T.l e).2) f j

variable (d₀ : Region S M p) (s : Setup d M γ ξ R K b) (w : Gaps S.M p T V E L K)
include d₀ s w
variable (many : LocalLists.length b ≤ n) (g : Group S p T M γ ξ E)
include many g

theorem agree (sub : F ⊆ E) (small : LocalLists.Small V F) :
    HighLists.Agree (table S T) F (4*bound M) γ ξ R b := by
  obtain ⟨t,i,_,sp⟩ := LocalLists.sample many
  have pos (j) : 4 < (t j).val := by have := sp.start j; omega
  obtain ⟨x,m⟩ := small.used
  have a := sub m
  let j := t ⟨0,s.vertical.steps⟩
  have lj : 4 < j.val := pos _
  have f := sep d₀ s w a lj (g.low _ a j) (g.far _ a j)
  refine ⟨anchor S T x,Height.h (anchor S T x) (center S p T x j),_,_,
    (fun k => t k.rev),unit w a,f,?_,?_⟩
  · intro y l k
    exact look d₀ s w ((small.near x m y l).sub sub) (pos k.rev) (g.near x a j y (sub l) _)
  intro k l lt y u z v
  have h (e) (m₀ : e ∈ F) (r) := high d₀ s w ((small.near x m e m₀).sub sub)
    (pos r) (g.low e (sub m₀) _)
  exact height d₀ s w ((small.near z v y u).sub sub) (sp.middle (Fin.rev_lt_rev.mpr lt))
    (g.low y (sub u) _) (h z v _) (h y u _)

theorem sparse : ThinAt V E ((L+1)^2 * (16*2)) :=
  HighLists.sparse s.vertical (by linarith only [d₀.big]) (seen w.toMarked)
    (fun _ => agree d₀ s w many g)

end
end Voronoi.PoleRows
