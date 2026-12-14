import Voronoi.Cubics.Expansion

/-!
# Uniform signs on the faces of a bounded window
-/

namespace Voronoi.Cubics

open Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n : ℕ} {a b c d t u v w x y z r R ε : ℝ}

variable {P : α → Polynomial ℝ} {i j : α}

/-- Strict minimum at a prescribed argument. -/
def LeastAt (P : α → Polynomial ℝ) (i : α) (z : ℝ) :=
  ∀ j, j ≠ i → (P i).eval z < (P j).eval z

def Bounds (P : α → Polynomial ℝ) (R a b : ℝ) :=
  0 < R ∧ ∀ i, ∀ z ∈ Icc a b, |(P i).eval z| < R

def Sides (P : α → Polynomial ℝ) (r ε R a b : ℝ) :=
  ∀ i, ∀ z ∈ Icc a b, 0 < test (P i) r ε z (-R) ∧ test (P i) r ε z R < 0

def Slice (P : α → Polynomial ℝ) (r ε R z : ℝ) (i : α) :=
  ∀ j, j ≠ i → ∀ u ∈ Icc (-R) R, test (P i) r ε z u < test (P j) r ε z u

variable [Fintype α]

theorem get_bound (P : α → Polynomial ℝ) (a b : ℝ) : ∃ R, Bounds P R a b := by
  have bound (i : α) : ∃ c : ℝ, ∀ z ∈ Icc a b, ‖(P i).eval z‖ ≤ c :=
    isCompact_Icc.exists_bound_of_continuousOn (P i).continuous.continuousOn
  choose c g using bound
  obtain ⟨r,h⟩ := (finite_range c).bddAbove
  refine ⟨|r|+1,by positivity,fun i z hz => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((g i z hz).trans (h (mem_range_self i))).trans_lt (by linarith [le_abs_self r])

variable (deg : ∀ i, (P i).natDegree ≤ 3)

include deg in
theorem sides_at (bound : Bounds P R a b) (r : ℝ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), Sides P r ε R a b := by
  refine eventually_all.mpr fun i => isCompact_Icc.eventually_forall_of_forall_eventually ?_
  intro z hz
  have f (v : ℝ) : Continuous (fun p : ℝ × ℝ => test (P i) r p.1 p.2 v) :=
    test_cont continuous_fst continuous_snd continuous_const
  have e := abs_lt.mp (bound.2 i z hz)
  exact (continuousAt_const.eventually_lt ((f (-R)).continuousAt (x:=(0,z))) (by
    simp only [test_zero (deg i)]; linarith)).and
    (((f R).continuousAt (x:=(0,z))).eventually_lt continuousAt_const (by
      simp only [test_zero (deg i)]; linarith))

include deg in
theorem slice_at (least : LeastAt P i z) (r R : ℝ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), Slice P r ε R z i := by
  refine eventually_all.mpr fun j => ?_
  by_cases e : j = i
  · exact Eventually.of_forall fun _ h => (h e).elim
  have f (j : α) : Continuous (fun p : ℝ × ℝ => test (P j) r p.1 z p.2) :=
    test_cont continuous_fst continuous_const continuous_snd
  apply Eventually.mono (p:=fun ε => ∀ u ∈ Icc (-R) R,
    test (P i) r ε z u < test (P j) r ε z u) _ (fun _ g _ => g)
  refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
  intro u _
  exact ((f i).continuousAt (x:=(0,u))).eventually_lt (f j).continuousAt (by
    simpa only [test_zero (deg i),test_zero (deg j),sub_lt_sub_iff_right] using least j e)

omit [Fintype α] in
theorem Sides.root (s : Sides P r ε R a b) (pos : 0 < R) (inb : z ∈ Icc a b) (i : α) :
    ∃ u ∈ Ioo (-R) R, test (P i) r ε z u = 0 := by
  have c : Continuous (test (P i) r ε z) :=
    test_cont continuous_const continuous_const continuous_id
  exact intermediate_value_Ioo' (by linarith : -R ≤ R) c.continuousOn
    ⟨(s i z inb).2,(s i z inb).1⟩

end
end Voronoi.Cubics
