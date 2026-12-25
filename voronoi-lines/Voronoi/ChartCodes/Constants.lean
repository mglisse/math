import Voronoi.ChartCodes.Test
import Voronoi.Exponent.TallDecomposition

/-!
# Fixed constants for the comparable-length case
-/

namespace Voronoi.ChartCodes

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies WalkBands Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {B : Scale R3} {j₀ : ℕ} {u₀ : ℝ} {M : Finset (Edge S)}
variable {M₀ : ℝ} {D g C : ℕ} {u : R3 → Fin g}

theorem uniform (d : ℕ) : Comparable d := by
  obtain ⟨j,cuts⟩ := RealAlgebra.Context.annular 0
  obtain ⟨ε,test⟩ := SixEdges.uniform cuts (by norm_num : (1:ℝ) ≤ 10000+1)
  let δ := ε/2000
  have p := test.pos
  have t : 0 < δ := by unfold δ; positivity
  have e : ε = 2000*δ := by unfold δ; ring
  have h : SixEdges.Test R3 0 j (10000+1) (2000*δ) := e ▸ test
  obtain ⟨D,pk⟩ := Spatial.packing Full (40/δ+1)
  obtain ⟨g,u,size⟩ := mesh R3 1 t
  let b := Exposure.charge 0 j d+1
  let m := Fintype.card (Fin g)*b+1
  refine ⟨m,max 1 (96000/(1000*δ)^2),δ/8000,Nat.succ_pos _,le_max_left _ _,
    by positivity,?_⟩
  intro M
  obtain ⟨k,c⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  refine ⟨LocalTilt.price m (Fintype.card (Fin g)) 2*(D*2)*(k+1),?_⟩
  intro S Z β n L T V E K η r s many high a y q v z
  exact comparable (q.pick (Fin.castLEOrderEmb many)) h (Nat.lt_succ_self _)
    (setup h (max_le_iff.mp high).2 a y) pk (u:=u) size (Nat.lt_succ_self _)
    v z c.le

end
end Voronoi.ChartCodes
