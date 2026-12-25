import Voronoi.LocalLists.Path

/-!
# Retaining every fifth observation
-/

namespace Voronoi.LocalLists

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}

def length (b : ℕ) := 5*(b+1)+1

structure Spaced (t : Fin b ↪o Fin n) (i j : Fin n) : Prop where
  start : ∀ k, i.val+4 < (t k).val
  middle : ∀ ⦃k l⦄, k < l → (t k).val+4 < (t l).val
  finish : ∀ k, (t k).val+4 < j.val

theorem sample (size : length b ≤ n) :
    ∃ (t : Fin b ↪o Fin n) (i j : Fin n), Spaced t i j := by
  unfold length at size
  let f (k : Fin b) : Fin n := ⟨5*(k.val+1),by omega⟩
  have sm : StrictMono f := by
    intro k l p
    change 5*(k.val+1) < 5*(l.val+1)
    omega
  refine ⟨OrderEmbedding.ofStrictMono f sm,⟨0,by omega⟩,⟨5*(b+1),size⟩,?_,?_,?_⟩
  · intro k
    change 0+4 < 5*(k.val+1)
    omega
  · intro k l p
    change 5*(k.val+1)+4 < 5*(l.val+1)
    omega
  intro k
  change 5*(k.val+1)+4 < 5*(b+1)
  omega

end
end Voronoi.LocalLists
