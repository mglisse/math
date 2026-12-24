import Voronoi.Road.Shift

/-!
# Combining the ordinary spatial scale with the normal scale
-/

namespace Voronoi.Road

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Breadth Travel
open Synchrony

open Tier

theorem outer (a : Current.Profile μ V) (t : Rate μ 0 P.labels) :
    Guard.Bound (χ:=χ) (fun S => ∃ T D U, Range (P.atQ (levels S.n)) S T D U) (Rate μ 2) := by
  obtain ⟨m,b,g,l,c,d⟩ := inner a t
  refine Tandem.spatial R3 R3 a m (R:=2) (J:=gap P) (.const 2) l (.const 1) c ?_
  rintro S ⟨T,D,U,v⟩
  have gauge : Gauge S id (fun _ => D) :=
    ⟨fun _ _ => v.pos,(ordinary S).expand,(ordinary S).along,
      fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (v.short _ h)⟩
  refine ⟨id,fun _ => D,⟨gauge,?_,fun _ _ _ _ _ _ _ _ => represents trivial⟩,?_⟩
  · intro _ _ _ _ _ _ _ A
    obtain ⟨i,u⟩ := A.full 0
    obtain ⟨j,l⟩ := A.full 1
    have e : 2*D < D := A.gaps (by decide : (0 : Fin 2) < 1) i u j l
    exact False.elim (by linarith only [v.pos,e])
  intro I sub O _ fit
  exact shift P _ (v.sub sub) d (O:=O) fit

end
end Voronoi.Road
