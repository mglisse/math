import Voronoi.LocalRoad.Plan

/-!
# A polynomial length test for the combined spatial key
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

theorem steps (v : MotionBound.Profile V) (t : Rate .height 0 x) :
    Rate .height 0 (fun h => Tandem.steps (V h) (x h)) :=
  ((Rate.const 2).mul (v.need.add t)).add (.const 1)

theorem charge (v : MotionBound.Profile V) (t : Rate .height 0 x) (c : Rate .height 1 f) :
    Rate .height 1 (fun h => Tandem.charge (V h) (x h) f h) :=
  (((steps v t).exp 2).mul ((v.price (fun h => (V h).need)).add c)).density

def Partition (Q : Sample R3 χ → Prop) (E : Type) [MetricSpace E] :=
  ∃ (B m : ℕ) (J : ℝ) (b g : ℕ → ℕ), 1 ≤ J ∧ Rate .height 0 b ∧ Rate .height 1 g ∧
    ∀ S, Q S → ∃ (β : Type) (z : Finset S.label → β), (S.M.image z).card ≤ B ∧
      ∀ i ∈ S.M, Tandem.Draw E (b (levels S.n)) J (g (levels S.n)) m (S.piece z i)

theorem together (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (F : Type) [MetricSpace F] [Nonempty F] {Q : Sample R3 χ → Prop}
    (v : MotionBound.Profile V) (m : ℕ) (t : Rate .height 0 x) (l : Rate .height 0 y)
    (outer : Rate .height 1 f) (inner : Rate .height 1 g₀)
    (u : ∀ S, Q S → ∃ W : R3 → E, ∃ w,
      Tandem.Plan S W w F (x (levels S.n)) (y (levels S.n)) m R J f (g₀ (levels S.n))) :
    Partition Q ((E × ℝ) × F) := by
  obtain ⟨B,pack⟩ := Spatial.packing (E × ℝ) 4000
  have two : 1 ≤ max (Tandem.gap R) J := (one_le_two.trans (Tandem.large R)).trans (le_max_left ..)
  have size := (l.add (.const 1)).add (steps v t)
  have price := (charge v t outer).maximum inner
  refine ⟨B*2+1,m,_,_,_,two,size,price,?_⟩
  intro S h
  obtain ⟨_,_,p⟩ := u S h
  exact p.groups (V (levels S.n)) pack

theorem groups (t : Rate .height 0 P.labels) : Partition (Ready P) ((R3 × ℝ) × R3) := by
  obtain ⟨m,b,g,l,c,p⟩ := plan t
  obtain ⟨V,v⟩ := MotionBound.motion χ
  exact together R3 R3 v m (R:=2) (J:=Road.gap P) (.const 2) l (.const 1) c
    fun S h => ⟨id,p S h⟩

end
end Voronoi.LocalRoad
