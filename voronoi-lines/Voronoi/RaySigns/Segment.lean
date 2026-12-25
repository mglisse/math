import Voronoi.RaySigns.Cone

/-!
# Transporting signs across the sector
-/

namespace Voronoi.RaySigns

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t s A C : ℝ} {X Y v : E} {p : Polar.Parameters E q}

theorem sign (ne : v ≠ 0) (near : |inner ℝ v f.e| ≤ ‖v‖/4)
    (st : ∀ t ∈ Set.Icc A C, f.Stable v t)
    (pA : 0 < A) (hθ : θ ∈ Set.Icc A C) (ht : t ∈ Set.Icc A C)
    (u : θ ≤ 1) (w : t ≤ 1) (bound : |x| ≤ t/2) :
    0 ≤ inner ℝ v (f.V t x) ↔ 0 < inner ℝ v (f.V θ 0) := by
  let g (s : ℝ) := inner ℝ v (f.V ((1-s)*θ+s*t) (s*x))
  have start : g 0 = inner ℝ v (f.V θ 0) := by simp [g]
  have finish : g 1 = inner ℝ v (f.V t x) := by simp [g]
  have cg : ContinuousOn g (Set.Icc 0 1) := by unfold g Frame.V; fun_prop
  have good (s) (e : s ∈ Set.Icc 0 1) : g s ≠ 0 := by
    obtain ⟨k,size,a⟩ := stay hθ ht (pA.trans_le hθ.1) u w bound e
    exact nonzero ne near (st _ k) (pA.trans_le k.1) size a
  rw [← start,← finish]
  constructor
  · intro l
    by_contra! r
    obtain ⟨s,m,t⟩ := intermediate_value_Icc (zero_le_one' ℝ) cg ⟨r,l⟩
    exact good s m t
  intro l
  by_contra! r
  obtain ⟨s,m,t⟩ := intermediate_value_Icc' (zero_le_one' ℝ) cg ⟨r.le,l.le⟩
  exact good s m t

end
end Voronoi.RaySigns
