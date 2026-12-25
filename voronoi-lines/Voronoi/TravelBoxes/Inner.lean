import Voronoi.TravelBoxes.Scope

/-!
# The local radius test inside a box of contacts
-/

namespace Voronoi.TravelBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel KeyNet Tier Budget
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {F₀ : Finset (Finset S.label)}

variable (A : NormalRows.Scheme d M c K) (v : Scope S U D H M c)
include A v

theorem inner_test (h L : ℕ) (close : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) O ≤ 2*D) :
    Realizes S.M (Guard.band S) R3 h L (NormalRows.length A h) (NormalRows.cost A L h) K := by
  let Y := S.inUnits O one_pos
  have w : Scope Y U D H M c := v.shift O
  obtain ⟨p,r⟩ := normals w.pos w.short
  have y : OpposedRows.High Y U D := by
    refine ⟨w.cap,w.pos,w.large,fun i l x f j m z t =>
      (w.common _ l _ f _ m _ t).trans (min_le_right _ _),?_⟩
    intro i m x f
    unfold Y
    rw [Bundle.translated_foot,← dist_eq_norm]
    linarith only [close _ m _ f,v.pos]
  have u : TurnKeys.Data Y U D H M c p :=
    ⟨y,w.strides,w.cost,fun i l x f j m z t =>
      (w.common _ l _ f _ m _ t).trans (min_le_left _ _),r.near,r.gap⟩
  refine ⟨p,NormalRows.test A u h L,?_⟩
  have g (i) : Guard.band Y i = Guard.band S i := congrArg Dyadic.idx (div_one (S.r i))
  intro i l j m eq
  exact (g i).symm.trans ((r.band w.bands l m eq).trans (g j))

end
end Voronoi.TravelBoxes
