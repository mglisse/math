import Voronoi.Switches.Grid

/-!
# Every nonempty subset of a generic winning set also occurs exactly
-/

namespace Voronoi.Switches

open Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {L B : β → Site R3} {S T : Finset β} {p q : R3}
variable {P : α → Polynomial ℝ} {i k l : α} {j : Fin m}

/-- Move a small distance in the linearizing chart. Coordinates belonging to
S increase together while every coordinate in the complement stays put. -/
theorem restrict [Fintype β] (ex : Exact L T p) (g : Regular L T p)
    (sub : S ⊆ T) (ne : S.Nonempty) :
    ∃ q, Exact L S q := by
  obtain ⟨f,h,e⟩ := g.chart
  let c (i : β) : ℝ := if i ∈ S then 1 else 0
  obtain ⟨v,d⟩ := g c
  let z (t : ℝ) := f p + t • v
  have y : Tendsto z (𝓝 0) (𝓝 (f p)) := by
    have a : Continuous z := by unfold z; fun_prop
    simpa [z] using (a.continuousAt (x:=0)).tendsto
  have a : Tendsto (fun t => f.symm (z t)) (𝓝 0) (𝓝 p) := by
    simpa [Function.comp_def,f.left_inv h] using
      (f.symm.continuousAt (f.map_source h)).tendsto.comp y
  have small := (y.eventually (eventually_mem_set.mpr
    (f.open_target.mem_nhds (f.map_source h)))).and (a.eventually (outside_near ex))
  obtain ⟨t,⟨tar,out⟩,pos⟩ :=
    ((small.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  have shift (i) (hi : i ∈ T) (j) (hj : j ∈ T) :
      (L i).score (f.symm (z t)) - (L j).score (f.symm (z t)) = t*(c i-c j) := by
    rw [e i hi j hj,f.right_inv tar]
    unfold z
    rw [inner_add_right,real_inner_smul_right,d i hi j hj,
      ← e i hi j hj,ex.tie hi hj,sub_self,zero_add]
  refine ⟨f.symm (z t),Exact.of_ties ne ?_ ?_⟩
  · intro i hi j hj
    exact sub_eq_zero.mp (by simpa [c,hi,hj] using shift i (sub hi) j (sub hj))
  · intro i hi j hj
    by_cases v : j ∈ T
    · have r := shift i (sub hi) j v
      simp only [c,if_pos hi,if_neg hj,sub_zero,mul_one] at r
      exact sub_pos.mp (r.symm ▸ (show 0 < t from pos))
    exact out i (sub hi) j v

theorem tri_card (d : k ≠ i) : (tri j i k).card = 3 :=
  by simp [tri,Ne.symm d]

theorem quad_card (d : k ≠ i) : (quad j i k).card = 4 := by
  unfold quad
  rw [Finset.card_insert_of_notMem (by simp [group,d]),group_card]

theorem tri_sub : tri j i k ⊆ quad j i k := by
  intro u hu
  simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl <;> simp [quad,group]

variable {W : Word P r} (G : Grid W m)

def Grid.three (u : Index m r) := tri u.1 (W.start u) (G.other u)
def Grid.four (u : Index m r) := quad u.1 (W.start u) (G.other u)

theorem Grid.face [Fintype α] (u : Index m r) : ∃ q, Exact G.L (G.three u) q :=
  restrict (G.win u) (G.generic.regular (G.win u)) tri_sub
    (Finset.card_pos.mp (by rw [three,tri_card (G.diff u)]; decide))

end
end Voronoi.Switches
