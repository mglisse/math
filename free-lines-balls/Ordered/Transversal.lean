import Ordered.Stations

/-!
# A line through all the open balls

The small angular scale leaves enough room to move from just inside
the axial disks to just inside all the off-axis disks. We give one point
of the common transversal in each open ball.
-/

open Filter Function
open scoped Topology
noncomputable section
namespace FreeLines.Ordered

variable {b m : ℕ} {L s : ℝ} {ι : Type*}

def Pierced (P : ι → Space) : Prop :=
  ∃ l : Line, Module.finrank ℝ l.direction = 1 ∧
    ∀ i, Metric.infDist (P i) (l : Set Space) < 1

theorem Pierced.nearby [Finite ι] {P : ι → Space} (h : Pierced P) :
    ∀ᶠ Q in 𝓝 P, Pierced Q := by
  obtain ⟨l,hl,h⟩ := h
  have t : ∀ᶠ Q in 𝓝 P, ∀ i, Metric.infDist (Q i) (l : Set Space) < 1 := by
    apply eventually_all.mpr
    intro i
    have c := (Metric.continuous_infDist_pt (l : Set Space)).comp
      (continuous_apply i : Continuous fun Q : ι → Space => Q i)
    exact c.continuousAt.eventually (gt_mem_nhds (h i))
  exact t.mono fun Q hQ => ⟨l,hl,hQ⟩

def through (B a : ℝ) : Chart := (1-a*B,a,0,0)

private theorem through_at {x y z B a : ℝ}
    (h : (1+a*(x-B)-y)^2+z^2-1 < 0) :
    Metric.infDist (point x y z) (graph (through B a) : Set Space) < 1 := by
  apply lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (eval_mem _ x))
  rw [← sq_lt_sq₀ dist_nonneg zero_le_one, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq,sq_abs]
  change (x-x)^2+(y-(1-a*B+a*x))^2+(z-(0+0*x))^2 < 1^2
  linarith only [h]

private theorem axial_inside (m : ℕ) {x B : ℝ} (l : x < B) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      Metric.infDist (axisCenter x) (graph (through B (angle m s)) : Set Space) < 1 := by
  have c : Continuous (fun t => 2*(x-B)+angle m t*(x-B)^2) := by unfold angle; fun_prop
  have n : ∀ᶠ t in 𝓝 (0:ℝ), 2*(x-B)+angle m t*(x-B)^2 < 0 :=
    c.continuousAt.eventually (gt_mem_nhds
      (show 2*(x-B)+angle m 0*(x-B)^2 < 0 by rw [angle_zero]; linarith))
  filter_upwards [n.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
  apply through_at
  linarith only [mul_neg_of_pos_of_neg (angle_pos m hs) h]

def drift (i : Fin m) (s : ℝ) := s^(m-i.val)

def shift (i : Fin m) (p B s : ℝ) := 1 + rate i s * (-B + angle m s * (p^2+1))

def insideTest (i : Fin m) (p B s : ℝ) := -2*shift i p B s +
  drift i s * (shift i p B s ^ 2 + 4*(rate i s)^2*p^2)

theorem angle_split (i : Fin m) (s : ℝ) : angle m s = drift i s * rate i s := by
  unfold angle drift rate
  rw [← pow_add, show m-i.val+(i.val+1) = m+1 by omega]

private theorem disk_inside (i : Fin m) (p B : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      Metric.infDist (leftCenter (angle m s) (posX i s) p)
        (graph (through B (angle m s)) : Set Space) < 1 := by
  have c : Continuous (insideTest i p B) := by
    unfold insideTest shift drift rate angle
    fun_prop
  have drift0 : drift i 0 = 0 := zero_pow (by omega)
  have h0 : insideTest i p B 0 < 0 := by
    unfold insideTest shift
    rw [drift0, rate_zero]
    norm_num
  have n : ∀ᶠ t in 𝓝 (0:ℝ), insideTest i p B t < 0 :=
    c.continuousAt.eventually (gt_mem_nhds h0)
  filter_upwards [n.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
  apply through_at
  have t : angle m s * posX i s = drift i s := by
    rw [angle_split i, mul_assoc, rate_posX i hs, mul_one]
  rw [mul_sub (angle m s), t]
  have lt := mul_neg_of_pos_of_neg (show 0 < drift i s from pow_pos hs _) h
  unfold insideTest shift at lt
  rw [angle_split i] at lt ⊢
  linarith only [lt]

theorem pierced (hL : 0 < L) (b m : ℕ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Pierced (centers b m L s) := by
  let B := grid L (Fin.last b)
  have h : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i,
      Metric.infDist (centers b m L s i) (graph (through B (angle m s)) : Set Space) < 1 := by
    apply eventually_all.mpr
    rintro (k|i)
    · apply axial_inside
      have e : station L k ≤ station L (Fin.last b) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fin.le_last k)) hL.le
      exact lt_of_le_of_lt e (lt_add_of_pos_right _ hL)
    · apply disk_inside
  exact h.mono fun _ hs => ⟨_,graph_finrank _,hs⟩

end FreeLines.Ordered
