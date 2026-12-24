import Voronoi.Overlay.Separate

/-!
# Discarding the single annulus that may straddle a threshold
-/

namespace Voronoi.Overlay

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β E F : Type} [Fintype α] [LinearOrder α]
variable {M N : Finset (Finset α)} {H : Finset (α × α)}
variable {i j : Finset α} {e : α × α} {m n b c d L C q : ℕ} {K R J a : ℝ}
variable {u : Finset α → E} {v : Finset α → F}

theorem split (A : Annuli (b+1+c) K) (k : 2 ≤ K) (R : ℝ) :
    (∃ f : Fin b ↪o Fin (b+1+c), 2*A.core < R ∧ ∀ t, 2*A.hi (f t) < R) ∨
    (∃ f : Fin c ↪o Fin (b+1+c), ∀ t, R ≤ A.lo (f t)) := by
  let j : Fin (b+1+c) := ⟨b,by omega⟩
  rcases lt_or_ge (2*A.hi j) R with low|high
  · let f : Fin b ↪o Fin (b+1+c) := Fin.castLEOrderEmb (by omega)
    left
    refine ⟨f,?_,?_⟩
    · linarith only [low,A.near j,A.valid j,A.core_pos,
        mul_le_mul_of_nonneg_right k A.core_pos.le]
    intro t
    have l : f t < j := t.isLt
    linarith only [low,A.gaps l,A.valid j,A.hi_pos (f t),
      mul_le_mul_of_nonneg_right k (A.hi_pos (f t)).le]
  right
  let f : Fin c ↪o Fin (b+1+c) :=
    OrderEmbedding.ofStrictMono (fun t => ⟨b+1+t.val,by omega⟩)
      (fun _ _ lt => Nat.add_lt_add_left lt _)
  refine ⟨f,fun t => ?_⟩
  have l : j < f t := by change b < b+1+t.val; omega
  exact high.trans ((mul_le_mul_of_nonneg_right k (A.hi_pos j).le).trans (A.gaps l))

omit [Fintype α] in
theorem select [MetricSpace E] {A : Annuli b K}
    (p : A.record (occurrences M) u i e.1 e.2) (f : Fin c ↪o Fin b) :
    (A.select f).record (occurrences M) u i e.1 e.2 :=
  ⟨p.1,fun k => p.2 (f k)⟩

end
end Voronoi.Overlay
