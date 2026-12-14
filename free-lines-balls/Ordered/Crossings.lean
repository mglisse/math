import Ordered.Stations

/-!
# Tangencies and strict inequalities in the ordered construction

Earlier off-axis disks test the near angular coordinate. Later ones,
after multiplication by a positive square, test the squared speed.
The remaining axial spheres use the exact quadratic factorization.
-/

open Filter Function
open scoped Topology
noncomputable section
namespace FreeLines.Ordered

variable {b m : ℕ} {i j : Fin m} {L s : ℝ} {e f : Bool} {z : Chart}

def normalized (L : ℝ) (k : Fin b) (i j : Fin m) (s : ℝ) :=
  system L (station L k) (grid 4 i) (grid 4 j) (angle m s) (rate j s) (ratio i j s)

def clearance (h j : Fin m) (s : ℝ) :=
  disk (grid 4 h) (angle m s) (rate j s) (ratio j h s) (ratio h j s)

def side (i j : Fin m) (e f : Bool) (s : ℝ) (z : Chart) :=
  sector (grid 4 i) (grid 4 j) 1 1 e f z ∧ 0 < z.2.2.2 ∧
  ∀ h : Fin m, h ≠ i → h ≠ j → 0 < clearance h j s z

theorem normalized_zero (L : ℝ) (k : Fin b) (lt : i < j) :
    normalized L k i j 0 = system L (station L k) (grid 4 i) (grid 4 j) 0 0 0 := by
  simp [normalized,ratio_zero lt]

theorem clearance_eq (h j : Fin m) (hs : 0 < s) (z : Chart) :
    (ratio j h s)^2 * residual (line (angle m s) (rate j s) z)
      (leftCenter (angle m s) (posX h s) (grid 4 h)) =
      (angle m s)^2 * clearance h j s z := by
  rw [disk_eq,mul_left_comm,hom,ratios h j hs]
  rfl

theorem clear_zero (lt : i < j) (e f : Bool) (h : Fin m) (hi : h ≠ i) (hj : h ≠ j) :
    0 < clearance h j 0 (start (grid 4 i) (grid 4 j) e f) := by
  let t := grid 4 i + sign e
  let v := speed (grid 4 j) t f
  rcases lt_or_gt_of_ne hj with l|l
  · have eq : clearance h j 0 (root t v) = 2*((t-grid 4 h)^2-1) := by
      unfold clearance
      rw [angle_zero, rate_zero, ratio_rev l.le, ratio_zero l]
      unfold disk poly slopeSq root
      dsimp only
      ring
    rw [show start (grid 4 i) (grid 4 j) e f = root t v from rfl,eq]
    exact mul_pos (by norm_num) (grid_strict (by norm_num : (2:ℝ) < 4) hi.symm e)
  · have eq : clearance h j 0 (root t v) = v^2 := by
      unfold clearance
      rw [angle_zero, rate_zero, ratio_zero l, ratio_rev l.le]
      simp [disk, poly, slopeSq, root]
    rw [show start (grid 4 i) (grid 4 j) e f = root t v from rfl,eq]
    exact sq_pos_of_pos (speed_pos (grid_gap (by norm_num) lt) e f)

theorem clearance_cont (h j : Fin m) : Continuous (uncurry (clearance h j)) := by
  unfold uncurry clearance disk poly slopeSq angle rate ratio
  fun_prop

theorem normalized_smooth (L : ℝ) (k : Fin b) (i j : Fin m) :
    ContDiff ℝ 1 (uncurry (normalized L k i j)) := by
  let x := station L k
  have a : ContDiff ℝ 1 (fun y : ℝ × Chart => row x (angle m y.1) (rate j y.1) y.2) := by
    unfold row poly slopeSq angle rate
    fun_prop
  have d : ContDiff ℝ 1 (fun y : ℝ × Chart => diff x (x+L) (angle m y.1) (rate j y.1) y.2) := by
    unfold diff slopeSq angle rate
    fun_prop
  have near : ContDiff ℝ 1 (fun y : ℝ × Chart =>
      disk (grid 4 i) (angle m y.1) (rate j y.1) 1 (ratio i j y.1) y.2) := by
    unfold disk poly slopeSq angle rate ratio
    fun_prop
  have far : ContDiff ℝ 1 (fun y : ℝ × Chart =>
      disk (grid 4 j) (angle m y.1) (rate j y.1) 1 1 y.2) := by
    unfold disk poly slopeSq angle rate
    fun_prop
  exact a.prodMk (d.prodMk ((near.add a).prodMk ((far.add a).add d)))

theorem side_near (lt : i < j) (e f : Bool) :
    ∀ᶠ y : ℝ × Chart in 𝓝 ((0:ℝ), start (grid 4 i) (grid 4 j) e f),
      side i j e f y.1 y.2 := by
  let x := start (grid 4 i) (grid 4 j) e f
  have hv : 0 < x.2.2.2 := speed_pos (grid_gap (by norm_num) lt) e f
  have hc : Continuous (fun y : ℝ × Chart => y.2.2.2.2) := by fun_prop
  unfold side
  apply Eventually.and (continuous_snd.continuousAt.eventually (start_sector _ _ e f).nearby)
  apply Eventually.and (hc.continuousAt.eventually (lt_mem_nhds hv))
  apply eventually_all.mpr
  intro h
  by_cases hi : h = i
  · exact Eventually.of_forall fun _ h' => (h' hi).elim
  by_cases hj : h = j
  · exact Eventually.of_forall fun _ _ h' => (h' hj).elim
  have p := clear_zero lt e f h hi hj
  have ev := ((clearance_cont h j).continuousAt (x := ((0:ℝ),x))).eventually (lt_mem_nhds p)
  exact ev.mono fun _ hy _ _ => hy

theorem certificate_of_zero (hL : 0 < L) (hs : 0 < s) (k : Fin b) (lt : i < j)
    (hz : normalized L k i j s z = 0) (hr : Regular (normalized L k i j s) z)
    (hp : side i j e f s z) :
    Certificate (support k i j) (centers b m L s) (line (angle m s) (rate j s) z) := by
  have h₂ : centers b m L s (support k i j).2.1 = axisCenter (station L k + L) := by
    change axisCenter (station L k.succ) = _
    rw [station_succ]
  have ha := angle_pos m hs
  have hR := rate_pos j hs
  obtain ⟨h0,hr'⟩ := contacts (k := support k i j) (P := centers b m L s)
    hL.ne' ha.ne' hR.ne' (station_ratio lt hs) (rate_posX j hs) rfl h₂ rfl rfl hz hr
  refine ⟨h0,hr',?_⟩
  rintro (l|h) hn
  · have ne : l ≠ k.castSucc ∧ l ≠ k.succ := by simpa [labels,support] using hn
    rw [centers, row_factor hz, mul_assoc (_ * _) (_ - _) (_ - _)]
    refine mul_pos ?_ (adjacent_sign hL k l ne.1 ne.2)
    have hv := hp.2.1
    unfold slopeSq
    positivity
  · have ne : h ≠ i ∧ h ≠ j := by simpa [labels,support] using hn
    rw [centers, ← mul_pos_iff_of_pos_left (sq_pos_of_pos (ratio_pos j h hs)),clearance_eq h j hs]
    exact mul_pos (sq_pos_of_pos ha) (hp.2.2 h ne.1 ne.2)

theorem one_branch (hL : 0 < L) (k : Fin b) (lt : i < j) (e f : Bool) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ l,
      Certificate (support k i j) (centers b m L s) l ∧
      sector (grid 4 i) (grid 4 j) (angle m s) (rate j s) e f l := by
  let x := start (grid 4 i) (grid 4 j) e f
  have hz : normalized L k i j 0 x = 0 := by rw [normalized_zero L k lt]; apply start_zero
  have hr : Regular (normalized L k i j 0) x := by rw [normalized_zero L k lt]; apply start_regular
  have ex := persist (P := side i j e f) (normalized_smooth L k i j) hz hr (side_near lt e f)
  filter_upwards [ex.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h hs
  obtain ⟨w,hw,reg,hp⟩ := h
  exact ⟨line (angle m s) (rate j s) w, certificate_of_zero hL hs k lt hw reg hp,
    hp.1.scale (angle_pos m hs) (rate_pos j hs)⟩

end FreeLines.Ordered
