import Voronoi.DiameterBoxes.Scope

/-!
# Testing the normal position in one box
-/

namespace Voronoi.DiameterBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel KeyNet Tier Budget DiameterRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c ε η θ : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {F₀ : Finset (Finset S.label)} {A : Scheme d}

theorem inner_test (v : Scope A S) (h L : ℕ)
    (close : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) O ≤ 2*2) :
    Realizes S.M (Guard.band S) R3 h L (DiameterRows.length A) (DiameterRows.cost A L) A.K := by
  let Y := S.inUnits O one_pos
  have w : Scope A Y := v.shift O
  obtain ⟨p,r⟩ := normals (S:=Y) (by norm_num : (0:ℝ) < 2) (fun _ m => (w.diam _ m).2)
  have y : PoleRows.Region Y A.M p := by
    refine ⟨by linarith only [A.reset.size.large],r,w.tall,w.diam,?_⟩
    intro i m x f
    unfold Y
    rw [Bundle.translated_foot,← dist_eq_norm]
    linarith only [close _ m _ f]
  refine ⟨p,DiameterRows.test A y w.common h L,?_⟩
  have g (i) : Guard.band Y i = Guard.band S i := congrArg Dyadic.idx (div_one (S.r i))
  intro i l j m eq
  exact (g i).symm.trans ((r.band w.bands l m eq).trans (g j))

end
end Voronoi.DiameterBoxes
