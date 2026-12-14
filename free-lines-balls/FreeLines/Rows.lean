import FreeLines.Vertex
import FreeLines.Roots
import Mathlib.Tactic.Positivity

/-!
# The three groups and their separations
-/

open Filter
open scoped Topology

noncomputable section
namespace FreeLines

variable {a b c n : ℕ} {L s : ℝ}

/-- The row of b+1 axial balls gives b adjacent pairs. -/
abbrev Label (a b c : ℕ) := Fin a ⊕ Fin (b+1) ⊕ Fin c

def station (L : ℝ) (i : Fin n) : ℝ := L * i.val
def grid (L : ℝ) (i : Fin n) : ℝ := station L i + L

def scene (a b c : ℕ) (L s : ℝ) : Label a b c → Space
  | .inl i => leftCenter s (-grid L i) (grid 4 i)
  | .inr (.inl k) => axisCenter (station L k)
  | .inr (.inr j) => farCenter s (grid L j)

def hits (i : Fin a) (k : Fin b) (j : Fin c) : Quad (Label a b c) :=
  (.inr (.inl k.castSucc), .inr (.inl k.succ), .inl i, .inr (.inr j))

theorem distinct_hits (i : Fin a) (k : Fin b) (j : Fin c) : (labels (hits i k j)).Nodup := by
  have hn : k.castSucc ≠ k.succ := by
    intro h
    have e : k.val = k.val + 1 := congrArg Fin.val h
    omega
  simp [labels, hits, hn]

theorem station_succ (L : ℝ) (k : Fin b) : station L k.succ = station L k + L := by
  simp [station, mul_add]

theorem station_nonneg (h : 0 < L) (i : Fin n) : 0 ≤ station L i :=
  mul_nonneg h.le (Nat.cast_nonneg _)

theorem le_grid (h : 0 < L) (i : Fin n) : L ≤ grid L i :=
  le_add_of_nonneg_left (station_nonneg h i)

theorem station_gap {i j : Fin n} (h : 0 < L) (e : i < j) : station L i + L ≤ station L j := by
  have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from e)
  simpa only [station, mul_add, mul_one] using mul_le_mul_of_nonneg_left this h.le

theorem grid_gap {i j : Fin n} (h : 0 < L) (e : i < j) : grid L i + L ≤ grid L j :=
  add_le_add_left (station_gap h e) _

/-- After either choice of sign at one grid point the distances from
every other grid point remain greater than one. -/
theorem grid_strict {i j : Fin n} (h : 2 < L) (e : i ≠ j) (f : Bool) :
    0 < (grid L i + sign f - grid L j)^2 - 1 := by
  have hl : 0 < L := by linarith
  have b : -1 ≤ sign f ∧ sign f ≤ 1 := by cases f <;> norm_num [sign]
  apply sub_pos.mpr
  rw [← sq_abs, one_lt_sq_iff₀ (abs_nonneg _), lt_abs]
  rcases lt_or_gt_of_ne e with lt|gt
  · right
    linarith only [grid_gap hl lt, b.2, h]
  · left
    linarith only [grid_gap hl gt, b.1, h]

theorem adjacent_sign (h : 0 < L) (k : Fin b) (m : Fin (b+1))
    (hk : m ≠ k.castSucc) (hl : m ≠ k.succ) :
    0 < (station L m - station L k) * (station L m - (station L k + L)) := by
  rcases lt_or_gt_of_ne hk with e|e
  · have g : station L m + L ≤ station L k := station_gap h e
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have gt : k.succ < m := by
      have u : k.val < m.val := e
      have v : m.val ≠ k.val + 1 := fun r => hl (Fin.ext r)
      change k.val + 1 < m.val
      omega
    have g := station_gap h gt
    rw [station_succ] at g
    exact mul_pos (by linarith) (by linarith)

def Separated {ι : Type*} (D : ℝ) (P : ι → Space) := ∀ i j, i ≠ j → D < dist (P i) (P j)

theorem Separated.nearby {ι : Type*} [Finite ι] {D : ℝ} {P : ι → Space} (h : Separated D P) :
    ∀ᶠ Q in 𝓝 P, Separated D Q := by
  unfold Separated
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases e : i = j
  · exact Eventually.of_forall fun _ hn => (hn e).elim
  have f : Continuous (fun Q : ι → Space => dist (Q i) (Q j)) := by fun_prop
  exact (f.continuousAt.eventually (lt_mem_nhds (h i j e))).mono fun _ hz _ => hz

private theorem coord {p q : Space} {D : ℝ} (t : Fin 3) (e : p t + D < q t) :
    D < dist p q := by
  apply lt_of_lt_of_le _ (PiLp.dist_apply_le p q t)
  rw [Real.dist_eq]
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

theorem scene_separated {D : ℝ} (h : 0 < L) (hD : D < L)
    (hs : station L (Fin.last b) + L < 1/s^2) :
    Separated D (scene a b c L s) := by
  have left (i : Fin a) (k : Fin (b+1)) :
      -grid L i + D < station L k := by linarith [le_grid h i, station_nonneg h k]
  have far (k : Fin (b+1)) : station L k + D < 1/s^2 := by
    have h' : station L k ≤ station L (Fin.last b) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (show k.val ≤ (Fin.last b).val from Nat.le_of_lt_succ k.isLt)) h.le
    linarith
  have both (i : Fin a) : -grid L i + D < 1/s^2 := by
    linarith [le_grid h i, station_nonneg h (Fin.last b)]
  intro u v ne
  rcases u with i|k|j <;> rcases v with i'|k'|j'
  · have e : i ≠ i' := fun eq => ne (by rw [eq])
    rcases lt_or_gt_of_ne e with lt|gt
    · rw [dist_comm]
      apply coord 0
      change -grid L i' + D < -grid L i
      linarith only [grid_gap h lt, hD]
    · apply coord 0
      change -grid L i + D < -grid L i'
      linarith only [grid_gap h gt, hD]
  · exact coord 0 (left i k')
  · exact coord 0 (both i)
  · rw [dist_comm]
    exact coord 0 (left i' k)
  · have e : k ≠ k' := fun eq => ne (by rw [eq])
    rcases lt_or_gt_of_ne e with lt|gt
    · exact coord 0 (show station L k + D < station L k' by linarith only [station_gap h lt, hD])
    · rw [dist_comm]
      exact coord 0 (show station L k' + D < station L k by linarith only [station_gap h gt, hD])
  · exact coord 0 (far k)
  · rw [dist_comm]
    exact coord 0 (both i')
  · rw [dist_comm]
    exact coord 0 (far k')
  · have e : j ≠ j' := fun eq => ne (by rw [eq])
    rcases lt_or_gt_of_ne e with lt|gt
    · exact coord 2 (show grid L j + D < grid L j' by linarith only [grid_gap h lt, hD])
    · rw [dist_comm]
      exact coord 2 (show grid L j' + D < grid L j by linarith only [grid_gap h gt, hD])

theorem scene_eventually {D : ℝ} (h : 0 < L) (hD : D < L) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Separated D (scene a b c L s) := by
  let R := station L (Fin.last b) + L
  have hc : Continuous (fun s : ℝ => R * s^2) := by fun_prop
  have ne : ∀ᶠ s in 𝓝 (0:ℝ), R*s^2 < 1 :=
    hc.continuousAt.eventually (eventually_lt_nhds (by norm_num : R * (0:ℝ)^2 < 1))
  filter_upwards [ne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hp
  exact scene_separated h hD ((lt_div_iff₀ (sq_pos_of_pos (show 0 < s from hp))).mpr hs)

end FreeLines
