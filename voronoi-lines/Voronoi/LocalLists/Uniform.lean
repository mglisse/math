import Voronoi.LocalLists.Select

/-!
# Converting large ratios and local gaps to common lists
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

theorem ready (q : Valid T V E L (2^k)) (l : ShortCore.Long T E k)
    (r : Simple V T.l E) (tiny : 1 ≤ η*2^k) (size : length b ≤ n) :
    ∃ t : Fin b ↪o Fin n, Ready (T.pick t) V E L (2^k) η := by
  obtain ⟨t,_,_,w⟩ := sample size
  refine ⟨t,q.pick t,r,?_⟩
  intro F s p
  exact common (q.sub s) (fun _ m => l _ (s m)) p tiny w

theorem two_labels (q : Valid T V E L K) (m : e ∈ E) :
    (2:ℕ) ≤ S.n := by
  have v := (q.core _ m).ne
  have c := card_le_univ ({(T.l e).1,(T.l e).2} : Finset S.label)
  simpa [card_pair v] using c

end
end Voronoi.LocalLists
