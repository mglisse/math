import Voronoi.Transverse.Repetition

/-!
# Applying the mixed chart to the interior blocks
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

open Height

def aligned (S : Sample R3 χ) (N : R3) (C c : ℝ) (i : Finset S.label) :=
  (∀ l ∈ i, Localized N (S.X i) (S.L l) (S.d i) (S.r i) C) ∧ c*S.d i ≤ ‖S.W N i‖

theorem Cap.interior (a : Cap τ K B S) (p : Parameters τ K η ε B)
    (d : Demand K η ε B R) (small : δ ≤ η/4)
    (A : Series S S.d (b+2) R) (ne : ∃ x y, mixed A δ η x y) :
    ∃ N, ‖N‖ = 1 ∧ ∀ ⦃x y⦄, mixed A δ η x y → ∀ t : Fin b,
      ∃ i ∈ A.part (Series.middle t), S.Hit i x y ∧ aligned S N (C₀ K B) (c₀ η) i := by
  obtain ⟨j,hj,best⟩ := cheapest ne
  refine ⟨view S j,(a.pose j (A.sub _ hj.1)).unit,?_⟩
  intro x y g t
  obtain ⟨i,hi,h⟩ := g.2 (Series.middle t)
  have f : 0 < Series.middle t := Fin.succ_pos t.castSucc
  have l : Series.middle t < Fin.last (b+1) := by
    change t.val+1 < b+1
    omega
  obtain ⟨w,z,link,step⟩ := a.couple p d small hj best f l hi g h
  exact ⟨i,hi,h,link.localize (a.short.2 i h.mem).le,link.away step⟩

theorem Cap.special (a : Cap τ K B S) (p : Parameters τ K η ε B)
    (d : Demand K η ε B R) (t : Log.Arc.Family R3 (C₀ K B) (c₀ η) η χ)
    (le : t.K ≤ R) (small : δ ≤ η/4) (tiny : δ ≤ t.δ)
    (A : Series S S.d (t.b+2) R) :
    Sparse univ (mixed A δ η) q t.l := by
  by_cases ne : ∃ x y, mixed A δ η x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  obtain ⟨N,u,v⟩ := a.interior p d small A ne
  let U := S.M.filter (aligned S N (C₀ K B) (c₀ η))
  have sub : U ⊆ S.M := filter_subset _ _
  let T := S.within U sub
  have axis : Axis T N (C₀ K B) := ⟨u,fun _ hi => (mem_filter.mp hi).2.1⟩
  have away : Away T N (c₀ η) := fun _ hi => (mem_filter.mp hi).2.2
  obtain ⟨Z,h⟩ := retain sub (fun k : Fin t.b => A.part (Series.middle k)) ne
    (K:=t.K) (by
      intro x y e k
      obtain ⟨i,hi,g,w⟩ := v e k
      exact ⟨i,hi,mem_filter.mpr ⟨g.mem,w⟩,g⟩)
    (by
      intro k l lt i hi m j hj _
      have o : Series.middle k < Series.middle l := Nat.add_lt_add_right lt 1
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (S.positive_d i (sub m)).le)
        (A.gaps o i hi j hj))
  refine (t.cover q T N axis away Z).mono ?_
  intro x y e
  exact ⟨⟨fun i hi hx => (e.1.1 i (sub hi) hx).trans
    (mul_le_mul_of_nonneg_right tiny (S.positive_d i (sub hi)).le),
    fun _ hi => e.1.2 _ (sub hi)⟩,h e⟩

end
end Voronoi.Transverse
