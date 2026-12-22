import Voronoi.Nearby.Plan

/-!
# Only the grouping by contact position remains
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}
variable {P : Angles χ} {F : Finset (Finset S.label)}

theorem positions (V : Motion χ) (P : Angles χ) (pa : 0 < A) :
    Feasible (χ:=χ) 0 (fun _ S => Turning A S ∧ Positions.Ready S) := by
  refine (positioned V P pa).spatial (by norm_num : (0:ℝ) < 1000) V.need (V.slow V.need) ?_
  rintro q S ⟨t,x,g,spread,G⟩
  refine ⟨x ∘ g,fun _ hi a => Positions.early_with (V.test q) (by norm_num) spread G hi a,?_⟩
  intro i _
  apply Sample.represents_inUnits _ (x (g i)) one_pos
  refine ⟨?_,Positions.at_origin spread G i⟩
  intro j hj
  exact t _ ((S.inside (f:=x ∘ g) (i:=i) (j:=j)).mp hj).1

theorem count (V : Motion χ) (P : Angles χ) (pa : 0 < A) : Feasible (χ:=χ) 1 (fun _ => Turning A) := by
  refine (positions V P pa).group ?_
  intro _ S h
  obtain ⟨i,p⟩ := S.choose_role 0
  let x := fun j => S.Q j (i j)
  refine ⟨x,fun j => 100*S.d j,fun _ hj =>
    mul_pos (by norm_num) (S.s.mark _ hj).pos,?_⟩
  intro c u _ g G
  have sub : (S.piece c u).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨h.sub sub,x,g,?_,G⟩
  intro j hj y hy
  have m := (S.inside (f:=c) (i:=u) (j:=j)).mp hj |>.1
  exact (S.s.mark j m).spread _ hy _ (p j m).1

end
end Voronoi.Nearby
