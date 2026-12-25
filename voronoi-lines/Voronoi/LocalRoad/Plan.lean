import Voronoi.LocalRoad.Shift

/-!
# Combining the normal key with the position of an ordinary contact
-/

namespace Voronoi.LocalRoad

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f f₀ g₀ x y : ℕ → ℕ} {V : ℕ → Motion χ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ N₀ : ℕ}

def Ready (P : Angles χ) (S : Sample R3 χ) :=
  ∃ T D U, Travel.Range (P.atQ (levels S.n)) S T D U ∧ Travel.Thin S T

theorem plan (t : Rate .height 0 P.labels) :
    ∃ (m : ℕ) (b g : ℕ → ℕ), Rate .height 0 b ∧ Rate .height 1 g ∧
      ∀ S, Ready P S → ∃ w, Tandem.Plan S (id : R3 → R3) w R3 2 (b (levels S.n)) m
        2 (Road.gap P) (fun _ => 1) (g (levels S.n)) := by
  obtain ⟨m,b,g,l,c,d⟩ := inner t
  refine ⟨m,b,g,l,c,?_⟩
  rintro S ⟨T,D,U,v,u⟩
  refine ⟨fun _ => D,?_⟩
  have gauge : Gauge S id (fun _ => D) :=
    ⟨fun _ _ => v.pos,(ordinary S).expand,(ordinary S).along,
      fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (v.short _ h)⟩
  refine ⟨⟨gauge,?_,fun _ _ _ _ _ _ _ _ => represents trivial⟩,?_⟩
  · intro _ _ _ _ _ _ _ A
    obtain ⟨i,u⟩ := A.full 0
    obtain ⟨j,l⟩ := A.full 1
    have e : 2*D < D := A.gaps (by decide : (0 : Fin 2) < 1) i u j l
    exact False.elim (by linarith only [v.pos,e])
  intro I sub O _ fit
  exact shift P _ (v.sub sub) (u.sub sub) d (O:=O) fit

end
end Voronoi.LocalRoad
