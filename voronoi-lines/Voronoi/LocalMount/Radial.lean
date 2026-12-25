import Voronoi.LocalMount.Selected

/-!
# Reading gaps directly from the measured distances
-/

namespace Voronoi.LocalMount

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder StarTriples Compression Mount LocalKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}

variable {R : Z → Annuli n (16*K)}

theorem Selected.length (w : Selected p A R) (k : 1 ≤ K) (e i a) :
    A.rad p e i a ∈ Set.Icc ((R e).lo i/2) (2*(R e).hi i) := by
  have v := w.inside e i a
  rw [LocalMount.length] at v
  have sm : 2*(R e).core ≤ (R e).lo i := by
    linarith only [(R e).near i,(R e).core_pos,mul_le_mul_of_nonneg_right k (R e).core_pos.le]
  let X := A.place p e a (A.X i e)
  let Y := A.place p e a (A.C e)
  let Z := A.origin p e a
  have l := w.close e a
  change dist X Y ∈ _
  exact ⟨by linarith only [l,v.1,sm,dist_triangle X Y Z],
    by linarith only [l,v.2,sm,(R e).valid i,(R e).core_pos,dist_triangle_right X Y Z]⟩

theorem origin (g : side a (A.f e) = side a (A.f z)) : A.origin p e a = A.origin p z a := by
  rw [Sheet.origin,Sheet.origin,Sheet.place,Sheet.place,site,site,g]

end
end Voronoi.LocalMount
