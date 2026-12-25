import Voronoi.StationBands.Origin

/-!
# The far contact after moving the origin
-/

namespace Voronoi.StationBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}
variable {s₁ : Bool} {x₀ y₀ : S.label}

theorem shifted (O : R3) (p : S.Hit I x₀ y₀) :
    (S.inUnits O one_pos).Hit I x₀ y₀ :=
  ⟨p.mem,p.left,p.right,p.ne⟩

namespace Close

variable (p : Close T O s i e)
include p

theorem positive : s < |station T O i e| :=
  by linarith only [p.long,p.estimates.1,(dist_nonneg.trans p.first)]

theorem far : Far (S.inUnits O one_pos) s (T.X i e) (T.l e).1 (T.l e).2 := by
  have t := dist_nonneg.trans p.first
  refine ⟨shifted _ p.hit,p.near,p.offset,?_,t.trans_lt p.positive⟩
  change _ ≤ |station T O i e|
  linarith only [t,p.estimates.1,p.long]

theorem sign : decide (0 ≤ station T O i e) = flag T e i :=
  same_sign ((shift_pos S O (T.X i e) (T.l e).1 (T.l e).2).trans_lt
    (p.first.trans_lt p.positive))

theorem gap (v : Close T O s j z) (u : 100*len T i e < len T j z) :
    10*|station T O i e| < |station T O j z| :=
  by linarith only [p.estimates.2,p.long,v.estimates.1,u,dist_nonneg.trans p.first]

end Close

end
end Voronoi.StationBands
