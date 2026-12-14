import Ordered.Limit

/-!
# Stations and angles at a common small parameter

The labels in the second summand are ordered. Label i (counting from zero)
has station s^(-(i+1)) and transverse parameter p = 4(i+1). All angles have
scale s^(m+1). The latter choice also leaves room for a strict transversal.
-/

open Filter Function
open scoped Topology
noncomputable section
namespace FreeLines.Ordered

abbrev Labels (b m : ℕ) := Fin (b+1) ⊕ Fin m
variable {b m : ℕ} {i j : Fin m} {L s : ℝ}

def angle (m : ℕ) (s : ℝ) := s^(m+1)
def rate (i : Fin m) (s : ℝ) := s^(i.val+1)
def posX (i : Fin m) (s : ℝ) := (rate i s)⁻¹
def ratio (i j : Fin m) (s : ℝ) := s^(j.val-i.val)

def centers (b m : ℕ) (L s : ℝ) : Labels b m → Space
  | .inl k => axisCenter (station L k)
  | .inr i => leftCenter (angle m s) (posX i s) (grid 4 i)

def support (k : Fin b) (i j : Fin m) : Quad (Labels b m) :=
  (.inl k.castSucc,.inl k.succ,.inr i,.inr j)

theorem nodup (k : Fin b) (lt : i < j) : (labels (support k i j)).Nodup := by
  have hn : k.castSucc ≠ k.succ := by
    intro h
    have e : k.val = k.val + 1 := congrArg Fin.val h
    omega
  simp [labels, support, hn, lt.ne]

@[simp] theorem angle_zero (m : ℕ) : angle m 0 = 0 := by simp [angle]
@[simp] theorem rate_zero (i : Fin m) : rate i 0 = 0 := by simp [rate]
@[simp] theorem ratio_zero (lt : i < j) : ratio i j 0 = 0 := zero_pow (by omega)
@[simp] theorem ratio_one (i : Fin m) (s : ℝ) : ratio i i s = 1 := by simp [ratio]
@[simp] theorem ratio_rev (lt : i ≤ j) (s : ℝ) : ratio j i s = 1 := by
  unfold ratio
  rw [Nat.sub_eq_zero_of_le lt,pow_zero]

theorem angle_pos (m : ℕ) (hs : 0 < s) : 0 < angle m s := pow_pos hs _
theorem rate_pos (i : Fin m) (hs : 0 < s) : 0 < rate i s := pow_pos hs _
theorem ratio_pos (i j : Fin m) (hs : 0 < s) : 0 < ratio i j s := pow_pos hs _

theorem rate_posX (i : Fin m) (hs : 0 < s) : rate i s * posX i s = 1 :=
  mul_inv_cancel₀ (rate_pos i hs).ne'

theorem ratios (i j : Fin m) (hs : 0 < s) :
    ratio j i s * (rate j s * posX i s) = ratio i j s := by
  rw [← mul_assoc, posX, ← div_eq_mul_inv, div_eq_iff (rate_pos i hs).ne']
  unfold ratio rate
  rw [← pow_add, ← pow_add, show i.val-j.val+(j.val+1) = j.val-i.val+(i.val+1) by omega]

theorem station_ratio (lt : i < j) (hs : 0 < s) :
    rate j s * posX i s = ratio i j s := by
  simpa only [ratio_rev lt.le,one_mul] using ratios i j hs

theorem after (x : ℝ) (i : Fin m) : ∀ᶠ s in 𝓝[>] (0:ℝ), x < posX i s := by
  have c : Continuous (fun t => rate i t * x) := by unfold rate; fun_prop
  have ne : ∀ᶠ t in 𝓝 (0:ℝ), rate i t * x < 1 :=
    c.continuousAt.eventually (eventually_lt_nhds (by simp : rate i 0 * x < 1))
  filter_upwards [ne.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
  rw [← mul_lt_mul_iff_right₀ (rate_pos i hs),rate_posX i hs]
  exact h

theorem farther (D : ℝ) (lt : i < j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), posX i s + D < posX j s := by
  have c : Continuous (fun t => ratio i j t + rate j t * D) := by unfold ratio rate; fun_prop
  have ne : ∀ᶠ t in 𝓝 (0:ℝ), ratio i j t + rate j t * D < 1 :=
    c.continuousAt.eventually
      (eventually_lt_nhds (by simp [ratio_zero lt] : ratio i j 0 + rate j 0 * D < 1))
  filter_upwards [ne.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
  rw [← mul_lt_mul_iff_right₀ (rate_pos j hs),mul_add,station_ratio lt hs, rate_posX j hs]
  exact h

private theorem coord {p q : Space} {D : ℝ} (e : p 0 + D < q 0) : D < dist p q := by
  apply lt_of_lt_of_le _ (PiLp.dist_apply_le p q 0)
  rw [Real.dist_eq]
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

theorem separated {D : ℝ} (hL : 0 < L) (hD : D < L) (b m : ℕ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Separated D (centers b m L s) := by
  unfold Separated
  apply eventually_all.mpr
  intro u
  apply eventually_all.mpr
  intro v
  by_cases e : u = v
  · exact Eventually.of_forall fun _ h => (h e).elim
  rcases u with k|i <;> rcases v with l|j
  · have ne : k ≠ l := fun h => e (by rw [h])
    apply Eventually.of_forall
    intro s _
    rcases lt_or_gt_of_ne ne with ht|ht
    · exact coord (show station L k + D < station L l by linarith only [station_gap hL ht,hD])
    · rw [dist_comm]
      exact coord (show station L l + D < station L k by linarith only [station_gap hL ht,hD])
  · filter_upwards [after (station L k + D) j] with s h _
    exact coord h
  · filter_upwards [after (station L l + D) i] with s h _
    rw [dist_comm]
    exact coord h
  · have ne : i ≠ j := fun h => e (by rw [h])
    rcases lt_or_gt_of_ne ne with ht|ht
    · filter_upwards [farther D ht] with s h _
      exact coord h
    · filter_upwards [farther D ht] with s h _
      rw [dist_comm]
      exact coord h

end FreeLines.Ordered
