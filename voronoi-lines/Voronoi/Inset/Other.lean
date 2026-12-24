import Voronoi.Inset.Times

/-!
# Taking alternate steps in a repeated graph test
-/

namespace Voronoi.Inset

open Finset Tickets
open scoped Classical
noncomputable section

variable {ι α κ τ : Type} [LinearOrder τ]
variable {I : Finset ι} {e : ι → α × α} {k : ι → κ} {p q : ι → τ}
variable {i j : ι} {b n D : ℕ}


theorem ordered {δ : Type} {a : δ → α × α} {x : Fin (2*b) → δ → ι}
    (t : Between I p q e k) (m : ∀ i j, x i j ∈ I)
    (u : ∀ i j, e (x i j) = a j) (v : ∀ i i' j, k (x i j) = k (x i' j))
    (h : ∀ i j, i < j → ∀ r s, p (x i r) < p (x j s)) :
    ∀ i j, i < j → ∀ r s, q (x (even i) r) < q (x (even j) s) := by
  intro i j o r s
  have y := t.high (m _ r) (m _ r) ((u (even i) r).trans (u (odd i) r).symm)
    (v _ _ _) (h _ _ (order i) r r)
  exact y.trans_lt ((h _ _ (skip o) r s).trans_le (t.low _ (m _ _)))

theorem Between.recurs [Fintype α] (t : Between I p q e k) (v : Recurs I q e k b D) :
    Recurs I p e k (2*b) D := by
  intro E x m u g h
  exact v E (fun i => x (even i)) (fun _ _ => m ..) (fun _ _ => u ..)
    (fun _ _ _ => g ..) (ordered (a:=fun j : E => j.val) t m u g h)

end
end Voronoi.Inset
