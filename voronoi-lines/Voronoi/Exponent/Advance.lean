import Voronoi.Exponent.Mesh
import Voronoi.Exponent.Pressure

/-!
# A block between two lifted tests

Each tested foot at a later mark need only dominate a fixed
multiple of the *earlier* diameter. Use alternate blocks for this
lower bound and for the witnesses. The diameter order then makes
all foot norms in one selected block smaller than all in the next.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count LiftedSlice
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q b N : ℕ} {K C c : ℝ} {S : Sample E χ}
variable {i j : Finset S.label} {x y : S.label}

namespace Sample

theorem positive_d (s : Sample E χ) : ∀ i ∈ s.M, 0 < s.d i :=
  fun i hi => (s.s.mark i hi).pos

theorem positive_r (s : Sample E χ) : ∀ i ∈ s.M, 0 < s.r i :=
  fun i hi => (s.s.mark i hi).positive

theorem ball (hi : i ∈ S.M) (hx : x ∈ i) (j : Finset S.label) (y : S.label) :
    ‖S.X i-S.Q i x‖^2 ≤ ‖S.X i-S.Q j y‖^2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    ((S.s.mark _ hi).wins.nearest hx y ((S.L y).station (S.X j))) 2

theorem far (hi : i ∈ S.M) : ∃ x ∈ i, S.d i/2 ≤ ‖S.Q i x‖ := by
  obtain ⟨x,hx,p⟩ := (S.s.mark i hi).far 0
  rw [dist_zero_right] at p
  exact ⟨x,hx,p⟩

end Sample

theorem Series.advancing_with (a : Series S S.d (2*b) K) {rate : ℝ} (test : MovingTest E q rate χ)
    (many : test.need ≤ b)
    (pc : 0 < c) (pC : 0 < C) (separation : rate*C ≤ c*K)
    (upper : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ C*S.d i)
    (gain : ∀ i ∈ S.M, ∀ j ∈ S.M, K*S.d i < S.d j →
      ∀ x ∈ j, c*S.d i ≤ ‖S.Q j x‖) :
    Sparse univ a.record q (test.price b (Budget.levels S.n)) := by
  let pre (t : Fin b) : Fin (2*b) := ⟨2*t.val,by omega⟩
  let sel (t : Fin b) : Fin (2*b) := ⟨2*t.val+1,by omega⟩
  have before (t : Fin b) : pre t < sel t := by simp [pre,sel]
  have after ⦃t u : Fin b⦄ (e : t < u) : sel t < pre u := by
    change 2*t.val+1 < 2*u.val
    omega
  obtain ⟨_,M,_,h,w⟩ := a.extrema S.d
  have mem (t) := a.sub t (h t)
  let lo := fun t => c*S.d (M (pre t))
  let hi := fun t => C*S.d (M (sel t))
  have pos (t) := S.positive_d _ (mem t)
  have bd (t : Fin b) (j) (hj : j ∈ a.part (sel t)) (x) (hx : x ∈ j) :
      ‖S.Q j x‖ ∈ Set.Icc (lo t) (hi t) :=
    ⟨gain _ (mem (pre t)) _ (a.sub _ hj) (a.gaps (before t) _ (h _) j hj) x hx,
     (upper _ (a.sub _ hj) x hx).trans
       (mul_le_mul_of_nonneg_left (w (sel t) j hj).2 pC.le)⟩
  refine test.cover (S:=S) many (a:=lo) (z:=hi) ?_ ?_ ?_ ?_
  · exact fun _ => mul_nonneg pc.le (pos _).le
  · intro t
    obtain ⟨x,hx,_⟩ := Sample.far (mem (sel t))
    obtain ⟨e,g⟩ := bd t _ (h _) x hx
    exact e.trans g
  · intro t u e
    have d := a.gaps (after e) _ (h _) _ (h _)
    unfold hi
    rw [← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right separation (pos (sel t)).le)
      (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left d pc)
  · intro x y g t
    obtain ⟨j,hj,m⟩ := g (sel t)
    exact ⟨j,m,fun _ e => bd t j hj _ (m.mem_of e)⟩

theorem Series.advancing {S : Sample E} (a : Series S S.d (2*b) K) (f : Frame E)
    (components : Uniform E q N) (many : length q N ≤ b)
    (pc : 0 < c) (pC : 0 < C) (separation : C ≤ c*K)
    (upper : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ C*S.d i)
    (gain : ∀ i ∈ S.M, ∀ j ∈ S.M, K*S.d i < S.d j →
      ∀ x ∈ j, c*S.d i ≤ ‖S.Q j x‖) :
    Sparse univ a.record q (cost b) :=
  a.advancing_with (moving f components) many pc pC (by simpa using separation) upper gain

/-- Here the same lower and upper tests work at every one of the
listed blocks. The bounds only need to hold for the two endpoints. -/
theorem Series.progress_with (a : Series S S.d b K) {rate : ℝ} (test : MovingTest E q rate χ)
    (many : test.need ≤ b)
    (pc : 0 < c) (pC : 0 < C) (small : c ≤ C) (separation : rate*C ≤ c*K)
    {G : S.label → S.label → Prop}
    (hits : ∀ ⦃x y⦄, G x y → ∀ t, ∃ i ∈ a.part t, S.Hit i x y ∧
      Band S i x y (c*S.d i) (C*S.d i)) :
    Sparse univ G q (test.price b (Budget.levels S.n)) := by
  obtain ⟨l,u,pos,up,gap,bounds⟩ := a.bounds S.positive_d
  refine test.cover (S:=S) many (a:=fun t => c*l t) (z:=fun t => C*u t)
    (fun t => mul_nonneg pc.le (pos t).le) ?_ ?_ ?_
  · exact fun t => mul_le_mul small (up t) (pos t).le pC.le
  · intro t v e
    have z := mul_le_mul_of_nonneg_right separation ((pos t).le.trans (up t))
    rw [mul_assoc,mul_assoc c] at z
    exact z.trans_lt (mul_lt_mul_of_pos_left (gap e) pc)
  · intro x y g t
    obtain ⟨i,hi,m,w⟩ := hits g t
    obtain ⟨p,r⟩ := bounds t i hi
    exact ⟨i,m,fun k h =>
      ⟨(mul_le_mul_of_nonneg_left p pc.le).trans (w k h).1,
      (w k h).2.trans (mul_le_mul_of_nonneg_left r pC.le)⟩⟩

theorem Series.progress {S : Sample E} (a : Series S S.d b K) (f : Frame E)
    (components : Uniform E q N) (many : length q N ≤ b)
    (pc : 0 < c) (pC : 0 < C) (small : c ≤ C) (separation : C ≤ c*K)
    {G : S.label → S.label → Prop}
    (hits : ∀ ⦃x y⦄, G x y → ∀ t, ∃ i ∈ a.part t, S.Hit i x y ∧
      Band S i x y (c*S.d i) (C*S.d i)) :
    Sparse univ G q (cost b) :=
  a.progress_with (moving f components) many pc pC small (by simpa using separation) hits

end Voronoi.Exponent.Nearest
