import Voronoi.AspectRows.Pointed

/-!
# Charging direction classes only where a pair occurs
-/

namespace Voronoi.AspectRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth Aspect
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {a A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}
variable {χ : Option ℕ}

open Bundle (gap)

theorem thin (b : Guard.Bound (χ:=χ) (Pointed τ c) (Rate .height 1)) :
    Guard.Bound (χ:=χ) (fun S => ∃ a, Thin τ c S a) (Rate .height 1) := by
  have cost : Guard.Bound (χ:=χ) (fun S => ∃ N, Pointed τ c (Bundle.orient S N)) (Rate .height 1) := by
    obtain ⟨f,s,h⟩ := b
    exact ⟨f,s,fun S ⟨N,l⟩ => h (Bundle.orient S N) l⟩
  obtain ⟨D,pack⟩ := Spatial.packing R3 4
  refine CourseCount.parts cost (4*D) ?_
  rintro S ⟨a,p⟩
  choose! V norm near using fun i m => p.band.direction p.pos (i:=i) m
  letI : DecidableEq R3 := Classical.typeDecidableEq _
  obtain ⟨T,z,sub,step,f⟩ := Bundle.patch_cover p.pos (S.M.image V)
  let N := fun i => z (V i)
  have g (i) (m : i ∈ S.M) : N i ∈ T ∧ dist (V i) (N i) ≤ a :=
    f _ (mem_image_of_mem V m)
  have h (i) (m : i ∈ S.M) (x) (hx : x ∈ i) : gap (S.L x).u (N i) ≤ 4*a := by
    refine (Bundle.gap_triangle _ (V i) _).trans ?_
    linarith only [near _ m _ hx,(g _ m).2]
  refine ⟨R3,N,?_,?_⟩
  · intro e _
    refine (card_le_card ?_).trans (Bundle.near_caps p.pos pack step (S.L e.1).u)
    intro Z b
    obtain ⟨i,m,rfl⟩ := mem_image.mp b
    obtain ⟨m,c⟩ := mem_occurrences.mp m
    exact mem_filter.mpr ⟨(g _ m).1,h _ m _ (mem_two.mp c).1⟩
  intro i m
  have unit : ‖N i‖ = 1 := by
    obtain ⟨j,l,e⟩ := mem_image.mp (sub (g _ m).1)
    rw [← e]
    exact norm _ l
  have s : (S.piece N i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨N i,a,⟨p.pos,p.size,(p.band.sub s).face (N i)⟩,N i,unit,?_⟩
  intro j u x v
  change ‖((S.L x).face (N i)).u-N i‖ ≤ 4*a
  rw [Bundle.face_gap _ unit,← (mem_fiber.mp u).2]
  exact h _ (s u) _ v

end
end Voronoi.AspectRows
