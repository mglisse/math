import Voronoi.JointRows.Trial
import Voronoi.Suffix.Family

/-!
# Suffix paths for rounds ordered at each vertex
-/

namespace Voronoi.SuffixRows

open Finset Timeline Endpoint Tickets Joint Lookup Relation Suffix
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

variable (f : Board ι α β γ)

/-- Only one path from each occurrence to the vertex reference
is required. All paths are in the suffix of that occurrence. -/
structure Trial (u : ι → ℕ) (o : Role) (E : Finset (δ × δ)) (b L : ℕ)
    (n : δ × δ → β) (v : δ → α) (q : δ → ι) (x : Fin b → δ × δ → ι) : Prop where
  labels : ∀ k, ∀ e ∈ E, ∀ a, v (side a e) = side a (f.trio.pair o (x k e))
  copies : ∀ a y r, (E.filter fun e => side a e = y ∧ n e = r).card ≤ L
  used : ∀ k, ∀ e ∈ E, f.name o (x k e) = n e
  later : ∀ k l, k < l → ∀ e ∈ E, ∀ w ∈ E, ∀ a, side a e = side a w →
    u (x k e) < u (x l w)
  linked : ∀ k, ∀ e ∈ E, ∀ a, u (x k e) ≤ u (q (side a e)) ∧
    Path u (f.link (axis o a)) (u (x k e)) (x k e) (q (side a e))
  cell : ∀ k l, ∀ e ∈ E, ∀ w ∈ E, o ≠ none → e.2 = w.2 → f.cell (x k e) = f.cell (x l w)

def Test (u : ι → ℕ) (o : Role) (b L C : ℕ) :=
  ∀ ⦃δ : Type⦄ [Fintype δ] (E : Finset (δ × δ))
    (name : δ × δ → β) (v : δ → α) (q : δ → ι) (x : Fin b → δ × δ → ι),
    Trial f u o E b L name v q x → Cheap E C

end
end Voronoi.SuffixRows
