import FreeLines.Contacts
import FreeLines.Rows

/-!
# Constructing vertices

We impose open conditions on the nonaxial balls before continuing a simple
zero. We use the exact axial factorization for the other balls afterwards.
-/

open Filter Function
open scoped Topology

noncomputable section
namespace FreeLines

variable {a b c : ℕ} {L s : ℝ} {z : Chart}

/-- Two open half-space tests distinguish the four roots. -/
def branch (p q : ℝ) (e f : Bool) (z : Chart) : Prop :=
  0 < sign e * (z.2.2.1-p) ∧ 0 < sign f * (z.2.2.2-q)

theorem branch.nearby {p q : ℝ} {e f : Bool} (h : branch p q e f z) :
    ∀ᶠ m in 𝓝 z, branch p q e f m := by
  have ht : Continuous (fun m : Chart => sign e * (m.2.2.1-p)) := by fun_prop
  have hv : Continuous (fun m : Chart => sign f * (m.2.2.2-q)) := by fun_prop
  exact Eventually.and (ht.continuousAt.eventually (lt_mem_nhds h.1))
    (hv.continuousAt.eventually (lt_mem_nhds h.2))

theorem branch.scale {p q : ℝ} {e f : Bool} (h : branch p q e f z) (hs : 0 < s) :
    branch (s*p) (s^2*q) e f (FreeLines.scale s z) := by
  unfold branch FreeLines.scale
  dsimp only
  rw [← mul_sub, ← mul_sub, mul_left_comm (sign e), mul_left_comm (sign f)]
  exact ⟨mul_pos hs h.1, mul_pos (sq_pos_of_pos hs) h.2⟩

private theorem unique_sign {e f : Bool} {v : ℝ}
    (h : 0 < sign e * v) (g : 0 < sign f * v) : e = f := by
  cases e <;> cases f <;> first | rfl | norm_num [sign] at h g; linarith

theorem branch.unique {p q : ℝ} {e f e' f' : Bool}
    (h : branch p q e f z) (g : branch p q e' f' z) : e = e' ∧ f = f' :=
  ⟨unique_sign h.1 g.1, unique_sign h.2 g.2⟩

/-- Strict conditions for the two off-axis groups and the sign branch.
The qualitative and explicit scale proofs establish them independently. -/
def side (L : ℝ) (i : Fin a) (j : Fin c) (e f : Bool) (s : ℝ) (z : Chart) :=
  branch (grid 4 i) (grid L j) e f z ∧ 0 < z.2.2.2 ∧
  (∀ h : Fin a, h ≠ i → 0 < leftTerm (-grid L h) (grid 4 h) s z) ∧
  (∀ h : Fin c, h ≠ j → 0 < farTerm (grid L h) s z)

private theorem side_near (hL : 2 < L) (i : Fin a) (j : Fin c) (e f : Bool) :
    ∀ᶠ y : ℝ × Chart in 𝓝 ((0:ℝ), root (grid 4 i+sign e) (grid L j+sign f)),
      side L i j e f y.1 y.2 := by
  let m := root (grid 4 i+sign e) (grid L j+sign f)
  have he : branch (grid 4 i) (grid L j) e f m := by
    simp [m, root, branch, ← sq]
  have hv : 0 < m.2.2.2 := by
    have le := le_grid (show 0 < L by linarith) j
    change 0 < grid L j + sign f
    cases f <;> norm_num [sign] <;> linarith
  have hc : Continuous (fun y : ℝ × Chart => y.2.2.2.2) := by fun_prop
  unfold side
  apply Eventually.and (continuous_snd.continuousAt.eventually he.nearby)
  apply Eventually.and (hc.continuousAt.eventually (lt_mem_nhds hv))
  apply Eventually.and
  · apply eventually_all.mpr
    intro h
    by_cases hn : h = i
    · exact Eventually.of_forall fun _ g => (g hn).elim
    have ha : 0 < leftTerm (-grid L h) (grid 4 h) 0 m := by
      rw [leftTerm_zero]
      have r : 2*m.1 + m.2.2.1^2 = 0 := by unfold m root; dsimp; ring
      rw [r, sub_zero]
      exact mul_pos (by norm_num) (grid_strict (by norm_num : (2:ℝ) < 4) (Ne.symm hn) e)
    have hcont := (leftTerm_smooth (-grid L h) (grid 4 h)).continuous
    have ev := (hcont.continuousAt (x := ((0:ℝ),m))).eventually (lt_mem_nhds ha)
    exact ev.mono fun _ hy _ => hy
  · apply eventually_all.mpr
    intro h
    by_cases hn : h = j
    · exact Eventually.of_forall fun _ g => (g hn).elim
    have ha : 0 < farTerm (grid L h) 0 m := by
      rw [farTerm_zero]
      exact grid_strict hL (Ne.symm hn) f
    have hcont := (farTerm_smooth (grid L h)).continuous
    have ev := (hcont.continuousAt (x := ((0:ℝ),m))).eventually (lt_mem_nhds ha)
    exact ev.mono fun _ hy _ => hy

theorem certificate_of_zero (hL : 2 < L) (hs : 0 < s)
    (i : Fin a) (k : Fin b) (j : Fin c) (e f : Bool)
    (hz : normalized L (station L k) (-grid L i) (grid 4 i) (grid L j) s z = 0)
    (hr : Regular (normalized L (station L k) (-grid L i) (grid 4 i) (grid L j) s) z)
    (hp : side L i j e f s z) :
    Certificate (hits i k j) (scene a b c L s) (scale s z) := by
  have hl : 0 < L := by linarith
  have h₂ : scene a b c L s (hits i k j).2.1 = axisCenter (station L k + L) := by
    change axisCenter (station L k.succ) = _
    rw [station_succ]
  obtain ⟨h0,hr'⟩ := contacts (k := hits i k j) (P := scene a b c L s)
    hl.ne' hs.ne' rfl h₂ rfl rfl hz hr
  refine ⟨h0,hr',?_⟩
  rintro (h|m|h) hn
  · have ne : h ≠ i := by simpa [labels, hits] using hn
    rw [scene, residual_left]
    exact mul_pos (sq_pos_of_pos hs) (hp.2.2.1 h ne)
  · have ne : m ≠ k.castSucc ∧ m ≠ k.succ := by simpa [labels, hits] using hn
    rw [scene, axial_factor hz, mul_assoc (_ * _) (_ - _) (_ - _)]
    refine mul_pos (mul_pos (pow_pos hs _) ?_) (adjacent_sign hl k m ne.1 ne.2)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hp.2.1)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · have ne : h ≠ j := by simpa [labels, hits] using hn
    rw [scene, residual_far hs.ne']
    exact hp.2.2.2 h ne

/-- Each of the four branches for a fixed choice of balls gives a free
transverse line for all sufficiently small positive values of s. -/
theorem one_branch (hL : 2 < L) (i : Fin a) (k : Fin b) (j : Fin c) (e f : Bool) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ l,
      Certificate (hits i k j) (scene a b c L s) l ∧
      branch (s*grid 4 i) (s^2*grid L j) e f l := by
  have ex := persist (P := side L i j e f)
    (normalized_smooth L (station L k) (-grid L i) (grid 4 i) (grid L j))
    (root_zero _ _ _ _ _ e f) (root_regular _ _ _ _ _ e f) (side_near hL i j e f)
  filter_upwards [ex.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h hs
  obtain ⟨z,hz,hr,hp⟩ := h
  exact ⟨scale s z, certificate_of_zero hL hs i k j e f hz hr hp, hp.1.scale hs⟩

end FreeLines
