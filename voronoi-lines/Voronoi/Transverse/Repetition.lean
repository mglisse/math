import Voronoi.Transverse.Retain

/-!
# The first and last diameter blocks of the mixed test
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

/-- Only the angular diameter of the cap is used. -/
structure Cap (τ K B : ℝ) (S : Sample R3 χ) : Prop where
  sep : Separated τ S
  short : SmallDiameter (H₀ K B) S
  pose : ∀ i ∈ S.M, Pose S i
  close : ∀ i ∈ S.M, ∀ j ∈ S.M, ‖view S i-view S j‖ ≤ 1

structure Demand (K η ε B R : ℝ) : Prop where
  one : 1 ≤ R
  step : gap K η B ≤ R
  first : 201 ≤ ε*R

def mixed (A : Series S S.d (b+2) R) (δ η : ℝ) (x y : S.label) :=
  (Tiny S δ x ∧ Huge S η y) ∧ A.record x y

namespace Cap
variable (a : Cap τ K B S) (p : Parameters τ K η ε B)
  (d : Demand K η ε B R) (small : δ ≤ η/4)
  {A : Series S S.d (b+2) R} {t : Fin (b+2)}

include a d in
theorem offsets (next : 0 < t) (h : i ∈ A.part t)
    (e : mixed A δ η x y) (l) (hl : l = x ∨ l = y) :
    ‖(S.L l).p‖ ≤ ε*S.d i := by
  obtain ⟨j,hj,z⟩ := e.2 0
  have v := (((S.L l).sizes (S.X j)).1.trans (a.short.1 j z.mem _ (z.mem_of hl)))
  have pj := S.positive_d j z.mem
  have pe : 0 < ε := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) d.first)
    (by linarith only [d.one] : 0 ≤ R)
  have w := mul_le_mul_of_nonneg_right d.first pj.le
  exact v.trans (w.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.gaps next _ hj _ h).le pe.le))

include a p d small in
theorem read (next : 0 < t) (h : i ∈ A.part t)
    (e : mixed A δ η x y) (m : S.Hit i x y) : Reading S i x y K η ε := by
  obtain ⟨u,hu,v,hv,g⟩ := (a.sep i m.mem).1
  refine ⟨m,a.pose _ m.mem,?_,(e.1.1 i m.mem m.left).trans
    (mul_le_mul_of_nonneg_right small (S.positive_d i m.mem).le),e.1.2 i m.mem m.right,
    a.offsets d next h e⟩
  exact ⟨4/τ,div_pos (by norm_num) p.positive,p.bound,u,hu,v,hv,
    across p.positive (S.L u).unit (S.L v).unit g⟩

def Last (A : Series S S.d (b+2) R) (δ η : ℝ) (j : Finset S.label) : Prop :=
  j ∈ A.part (Fin.last (b+1)) ∧ ∃ x y, mixed A δ η x y ∧ S.Hit j x y

theorem cheapest (some : ∃ x y, mixed A δ η x y) :
    ∃ j, Last A δ η j ∧ ∀ l, Last A δ η l → mass S j ≤ mass S l := by
  let W := S.M.filter (Last A δ η)
  have ne : W.Nonempty := by
    obtain ⟨x,y,g⟩ := some
    obtain ⟨j,hj,h⟩ := g.2 (Fin.last (b+1))
    exact ⟨j,mem_filter.mpr ⟨h.mem,hj,x,y,g,h⟩⟩
  obtain ⟨j,h,w⟩ := exists_min_image W (mass S) ne
  exact ⟨j,(mem_filter.mp h).2,fun l z => w l
    (mem_filter.mpr ⟨A.sub _ z.1,z⟩)⟩

include a p d small in
theorem couple (final : Last A δ η j)
    (best : ∀ l, Last A δ η l → mass S j ≤ mass S l)
    (next : 0 < t) (prior : t < Fin.last (b+1)) (h : i ∈ A.part t)
    (e : mixed A δ η x y) (m : S.Hit i x y) :
    ∃ w z, Link S i j x y w z K η ε B ∧ gap K η B*S.d i ≤ S.d j := by
  obtain ⟨l,hl,f⟩ := e.2 (Fin.last (b+1))
  have first := a.read p d small next h e m
  have last : 0 < Fin.last (b+1) := next.trans prior
  have cost := (best _ ⟨hl,x,y,e,f⟩).trans
    (p.toRatios.compare first (a.read p d small last hl e f) (a.close _ m.mem _ f.mem))
  obtain ⟨hj,w,z,g,k⟩ := final
  have sep := (A.gaps prior _ h _ hj).le
  have pd := first.pose.pd
  have le : ε ≤ 1 := by linarith only [p.toRatios.thin,p.toRatios.small]
  exact ⟨w,z,⟨p.toRatios,first,a.read p d small last hj g k,a.close _ m.mem _ k.mem,
    (le_mul_of_one_le_left pd.le d.one).trans sep,cost,
    fun l u => (a.offsets d next h g l u).trans (mul_le_of_le_one_left pd.le le)⟩,
    (mul_le_mul_of_nonneg_right d.step pd.le).trans sep⟩
end Cap

end
end Voronoi.Transverse
