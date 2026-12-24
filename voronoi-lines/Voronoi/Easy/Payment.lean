import Voronoi.Easy.Minimum
import Voronoi.Soft.Count
import Voronoi.Breadth.Count

/-!
# Counting only the short chord and breadth alternatives
-/

namespace Voronoi.Easy

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors Links
open scoped Classical
noncomputable section

variable {α : Type} {L : α → Site R3} {S T W : Finset α} {i j k l : α}
variable {Y : R3} {d h : ℝ} {a b x y : Site R3}
variable [LinearOrder α] [Fintype α] {M F G : Finset (Finset α)}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α}
variable {n m r s p D : ℕ} {f : ℕ → ℕ}

open Exponent.Budget Orders

variable {χ : Option ℕ} {R : Sample R3 χ} {J : Finset R.label}

def Admissible (R : Sample R3 χ) :=
  ∀ i ∈ R.M, i.card = 3 ∧ Simple R.L i (R.X i)

theorem alternatives (p : Admissible R) (u : J ∈ R.M) :
    (Soft.Large R 10 J ∧ Clusters.Shape R 10 J) ∨
    Breadth.BroadAt R.L (1/10) J (R.X J) (R.d J) := by
  obtain ⟨size,d,b,h⟩ := p _ u
  obtain ⟨i,x,j,y,e⟩ := (R.s.mark J u).attained
  have l : R.d J ≤ d := e.symm.trans_le (b _ x _ y)
  rcases h with g|⟨a,t,c,v,k⟩
  · left
    refine ⟨?_,fun m => by omega⟩
    intro a t c v ne
    left
    have r := l.trans (g c v a t ne.symm)
    rw [chord,dist_eq_norm] at r
    exact r
  · exact .inr ⟨a,t,c,v,(mul_le_mul_of_nonneg_left l (by norm_num)).trans k⟩

theorem payment (r : ℕ) (χ : Option ℕ) :
    Guard.Bound (χ:=χ) Admissible (Agreement.Bound r) := by
  obtain ⟨V,pv⟩ := Interleave.motion χ r
  obtain ⟨A,pa⟩ := Interleave.angles χ
  have w := Breadth.all_breadths_at V A (pv _) (pa _) (by norm_num : (0:ℝ) < 1/10)
  apply (Soft.count_at (χ:=χ) r (by norm_num : (1:ℝ) ≤ 10)).split w
  intro S f
  let z := fun i => decide (Soft.Large S 10 i ∧ Clusters.Shape S 10 i)
  refine ⟨z,?_⟩
  intro i _
  by_cases e : z i = true
  · left
    intro j m
    exact of_decide_eq_true ((mem_fiber.mp m).2.trans e)
  right
  intro j m
  have l := alternatives f (mem_fiber.mp m).1
  exact l.resolve_left (fun g => e ((mem_fiber.mp m).2.symm.trans (decide_eq_true g)))

end
end Voronoi.Easy
