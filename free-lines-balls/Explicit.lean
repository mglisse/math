import Explicit.Roots
import FreeLines

/-!
# Certified coordinates at an explicit scale

Appendix B of PROOF.md with the same constants and the same rational formula.
The proof is independent of taking a limit at scale zero.
-/

open Filter
open scoped Topology
noncomputable section
namespace FreeLines.Explicit

variable {a b c n : ℕ} {L D M s : ℝ}

private theorem grid_bound {H : ℝ} (h : 0 < H) (hL : H ≤ L) (hm : L*n ≤ M) (i : Fin n) :
    |grid H i| ≤ M := by
  have hi : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  rw [abs_of_pos (lt_of_lt_of_le h (le_grid h i))]
  calc
    grid H i = H*(i.val+1:ℝ) := by simp [grid, station, mul_add]
    _ ≤ L*n := mul_le_mul hL hi (by positivity) (h.le.trans hL)
    _ ≤ M := hm

private theorem grid_distinct {i j : Fin n} (hL : 4 ≤ L) (ne : i ≠ j) :
    4 ≤ |grid L i - grid L j| := by
  have h : 0 < L := by linarith
  rw [le_abs]
  rcases lt_or_gt_of_ne ne with ht | ht
  · right
    linarith only [grid_gap h ht, hL]
  · left
    linarith only [grid_gap h ht, hL]

private theorem far_station (hL : 4 ≤ L) (hl : L ≤ M) (hm : L*b ≤ M)
    (hs : 0 < s) (h : s ≤ 1/(100*M^2)) : station L (Fin.last b) + L < 1/s^2 := by
  have hM : 4 ≤ M := hL.trans hl
  have k : 2*M < 100*M^2 := by nlinarith
  have pos : 0 < 100*M^2 := by linarith
  have ss : s ≤ 1 := h.trans ((div_le_iff₀ pos).mpr (by linarith))
  have eq : 100*M^2 ≤ 1/s :=
    (le_div_iff₀ hs).mpr (by rw [mul_comm]; exact (le_div_iff₀ pos).mp h)
  calc
    station L (Fin.last b) + L = L*b + L := rfl
    _ ≤ 2*M := by linarith
    _ < 1/s := k.trans_le eq
    _ ≤ 1/s^2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem realize (hL : 4 ≤ L) (hs : 0 < s) (h : s ≤ 1/(100*M^2))
    (hl : L ≤ M) (ha : L*a ≤ M) (hb : L*b ≤ M) (hc : L*c ≤ M)
    (w : Choice a b c) : ∃ l, realizes L s (scene a b c L s) w l := by
  rcases w with ⟨i,k,j,e,f⟩
  have h0 : 0 < L := by linarith
  have hp := grid_bound (by norm_num : (0:ℝ) < 4) hL ha
  have ha' (r : Fin a) : |-grid L r| ≤ M := by
    rw [abs_neg]
    exact grid_bound h0 le_rfl ha r
  let B : Box := ⟨M,s,grid 4 i,grid L j,e,f,hL.trans hl,hs,h,hp i,grid_bound h0 le_rfl hc j⟩
  have hy : |station L k + L| ≤ M := grid_bound h0 le_rfl hb k
  have hx : |station L k| ≤ M := by
    rw [abs_of_nonneg (station_nonneg h0 k)]
    linarith only [h0,(abs_le.mp hy).2]
  obtain ⟨z,hz,hz0,reg⟩ := B.root (L := L) hx hy (ha' i)
  have he : branch B.p B.q e f (B.center z) := by
    change 0 < sign e * (B.t z - B.p) ∧ 0 < sign f * (B.v z - B.q)
    rw [Box.t, Box.v,add_sub_cancel_left,add_sub_cancel_left]
    exact ⟨Box.shift_pos e (coords hz).2.2.1, Box.shift_pos f (coords hz).2.2.2⟩
  have sideB : side L i j e f s (B.center z) := by
    refine ⟨he, B.v_pos (hL.trans (le_grid h0 j)) hz, ?_, ?_⟩
    · intro m ne
      exact B.avoid_near hz (ha' m) (hp m) (grid_distinct le_rfl (Ne.symm ne))
    · intro m ne
      exact B.avoid_far hz (grid_distinct hL (Ne.symm ne))
  exact ⟨scale s (B.center z),certificate_of_zero (by linarith) hs i k j e f hz0 reg sideB,
    he.scale hs⟩

/-- All 4abc vertices at the specified centers and throughout some open
neighborhood. M can be any upper bound on the row lengths and L. -/
theorem scene_many (hL : 4 ≤ L) (hD : D < L) (hl : L ≤ M)
    (ha : L*a ≤ M) (hb : L*b ≤ M) (hc : L*c ≤ M) (hs : 0 < s) (h : s ≤ 1/(100*M^2)) :
    ∀ᶠ P in 𝓝 (scene a b c L s), Many D (4*a*b*c) P :=
  nearby_realizations (scene_separated (by linarith) hD (far_station hL hl hb hs h))
    (realize hL hs h hl ha hb hc)

/-- The formula in the appendix. -/
def size (a b c : ℕ) (L : ℝ) : ℝ := L * (max a (max b c) : ℕ)
def parameter (a b c : ℕ) (L : ℝ) : ℝ := 1 / (100 * size a b c L ^ 2)

theorem at_parameter (ha : 0 < a) (b c : ℕ) (hL : 4 ≤ L) (hD : D < L) :
    Many D (4*a*b*c) (scene a b c L (parameter a b c L)) := by
  have pos : 0 < L := by linarith
  let t := max a (max b c)
  have aux {m : ℕ} (hm : m ≤ t) : L*m ≤ size a b c L :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) pos.le
  have A := aux (m := a) (le_max_left ..)
  have B := aux (m := b) ((le_max_left ..).trans (le_max_right ..))
  have C := aux (m := c) ((le_max_right ..).trans (le_max_right ..))
  have hl : L ≤ size a b c L := by
    have e := aux (m := 1) (ha.trans_le (le_max_left ..))
    simpa using e
  have hM : 0 < size a b c L := pos.trans_le hl
  have hp : 0 < parameter a b c L := by unfold parameter; positivity
  exact (scene_many hL hD hl A B C hp le_rfl).self_of_nhds

end FreeLines.Explicit
