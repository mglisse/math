import Voronoi.LocalFrames.Choice

/-!
# The frame and comparison hypotheses for one bounded test
-/

namespace Voronoi.LocalFrames

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale Exposure Sectors
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k x y z u v a : S.label} {r s : Fin (S.k+2)} {V : Finset S.label}
variable {Y : Layout S} {safe : Safety S} {F : S.label → S.label → Prop}
variable {L : S.label → Site R3} {p : Polar.Parameters R3 q}
variable {W : Finset (S.label × S.label)} {o : Bool}
open Ribbon (Edges Rows)
variable {row : Rows S F n} {g : Prepared Y p row b o}

theorem trial [Nonempty S.label] (g : Prepared Y p row (need p d+1) o)
    (size : (labels S F).card ≤ 9*q+6) (roles : RoleGraph S F r s)
    (good : Good Y safe) (sc : Scale p.ε p.K) (meas : Measures S row W (directed Y.1 o)) :
    AngleRules.Supplied (directed Y.1 o) W := by
  obtain ⟨t,H,X,z,w,u⟩ := scene g size roles good meas
  exact ⟨F,g.f,_,_,_,H,X,u,sc,meas.sub,fun _ _ => Regular.earlier w z good meas,
    meas.lower,Regular.division w z meas⟩

/-- After one global perturbation, this applies to any test of bounded
size. All the intermediate steps establishing the comparisons can have
been taken on other edges. -/
theorem read {c ε η J s₀ : ℝ} {w : Finset S.label → ℝ} {V : R3}
    (sup : Supplies Y p c n (need p d+1)) (good : Good Y safe) (sc : Scale p.ε p.K)
    (d₀ : Breadth.Steps S c ε η J s₀ w F n) (v : Facing.Directional d₀ V)
    (size : (labels S F).card ≤ 9*q+6) (roles : RoleGraph S F r s)
    (e : Edges S F) (meas : Measures S d₀.row W (directed Y.1 o)) :
    AngleRules.Supplied (directed Y.1 o) W := by
  letI : Nonempty S.label := ⟨e.val.1⟩
  obtain ⟨g⟩ := sup d₀ v e o
  exact trial g size roles good sc meas

end
end Voronoi.LocalFrames
