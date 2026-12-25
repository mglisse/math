import Voronoi.SmallStars.TwoEnds

/-!
# Charging continued edges and retaining comparable ones
-/

namespace Voronoi.SmallStars

open Finset GraphCopies LocalLists Endpoint Compression
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}

theorem trim (p : One V E P)
    (cost : ∀ a, ∀ U ⊆ E, Meet V U a → (∀ e ∈ U, ¬ More V E a P e) →
      (∀ e ∈ U, More V E (!a) P e) → U.card ≤ n)
    (test : ∀ F ⊆ E, (∀ a, ∀ e ∈ F, ¬ More V E a P e) → ThinAt V F J) :
    ThinAt V E (n+(n+J)) := by
  refine ShortCore.split (More V E false P) ?_ ?_
  · intro F s q
    apply one_end true
    intro U t m
    exact cost _ U (t.trans s) m (fun e h => p _ (s (t h)) (q _ (t h)))
      (fun _ h => q _ (t h))
  intro F s q
  refine ShortCore.split (More V E true P) ?_ ?_
  · intro H j g
    apply one_end false
    intro U t m
    exact cost _ U ((t.trans j).trans s) m (fun e h => q _ (j (t h)))
      (fun _ h => g _ (t h))
  intro H j g
  refine test H (j.trans s) ?_
  intro a e h
  cases a
  · exact q _ (j h)
  exact g _ h

end
end Voronoi.SmallStars
