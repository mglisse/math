import Voronoi.StationBands.Length

/-!
# What a small translation costs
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

def station (T : Table S Z n) (O : R3) (i : Fin n) (e : Z) :=
  pos (S.inUnits O one_pos) (T.X i e) (T.l e).2

structure Close (T : Table S Z n) (O : R3) (s : ℝ) (i : Fin n) (e : Z) : Prop where
  hit : S.Hit (T.X i e) (T.l e).1 (T.l e).2
  first : dist (contact T i e false) O ≤ s
  last : dist (T.Q e true) O ≤ s
  long : 1000*s < len T i e

namespace Close

variable (p : Close T O s i e)
include p

theorem near : ‖(S.inUnits O one_pos).Q (T.X i e) (T.l e).1‖ ≤ s := by
  rw [Sample.shift]
  exact p.first

theorem offset : ‖((S.inUnits O one_pos).L (T.l e).2).p‖ ≤ s := by
  have v : ‖(S.inUnits O one_pos).Q (T.C e) (T.l e).2‖ ≤ s := by
    rw [Sample.shift]
    exact p.last
  exact (Site.sizes _ _).1.trans v

theorem estimates :
    len T i e ≤ 2*s+|station T O i e| ∧ |station T O i e| ≤ len T i e+s := by
  let R := S.inUnits O one_pos
  let x := T.l e
  let X := T.X i e
  have u : dist (contact T i e true) O ≤ s+|station T O i e| := by
    have t : ‖R.Q X x.2‖ ≤ s+|station T O i e| :=
      (foot_le (S:=R) X x.2).trans (add_le_add p.offset le_rfl)
    unfold R at t
    rw [Sample.shift] at t
    exact t
  have v : |station T O i e| ≤ dist (contact T i e true) O := by
    have a := station_le (S:=S.inUnits O one_pos) X x.2
    rw [Sample.shift] at a
    exact a
  unfold len
  have r := p.first
  constructor
  · linarith only [dist_triangle_right (contact T i e true) (contact T i e false) O,u,r]
  exact v.trans ((dist_triangle _ (contact T i e false) _).trans (add_le_add le_rfl r))

end Close

end
end Voronoi.StationBands
