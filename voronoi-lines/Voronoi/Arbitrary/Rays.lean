import Voronoi.Arbitrary.Targets

/-!
# Along the spoke to a representative, the incident label wins strictly
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

open Frame

variable [Fintype α] {Z : Rep α → R3}

noncomputable def key (L : α → Site R3) (x y : R3) (i : α) : Rep α :=
  (i,if Alone L (winners L x) x i then true else side (inner ℝ (L i).u (direction (y-x))))

@[simp] theorem key_label : (key L x y i).1 = i := rfl

theorem key_alone (a : Alone L (winners L x) x i) : key L x y i = (i,true) := by
  simp [key,a]

theorem key_shared (a : ¬ Alone L (winners L x) x i) :
    sign (key L x y i).2 * inner ℝ (L i).u (direction (y-x)) =
    |inner ℝ (L i).u (direction (y-x))| := by
  simp [key,a]

structure Spoke (L : α → Site R3) (x : R3) (t : ℝ) (y : R3) (i : α) : Prop where
  sphere : dist y x = t
  multi : 2 ≤ mult L y
  wins : i ∈ winners L y

noncomputable def rawSpoke (L : α → Site R3) (x : R3) (Z : Rep α → R3) (y : R3) (i : α)
    (s : ℝ) := chord (direction (y-x)) (Z (key L x y i)) s

noncomputable def ray (L : α → Site R3) (x : R3) (Z : Rep α → R3) (y : R3) (i : α)
    (s : ℝ) := direction (rawSpoke L x Z y i s)

structure Link (L : α → Site R3) (x : R3) (t : ℝ) (Z : Rep α → R3) : Prop where
  slice : Slice L x t
  aims : Aims L (winners L x) x t Z

namespace Spoke

variable [Nonempty α] (h : Spoke L x t y i) (f : Link L x t Z)
include h f

theorem label : i ∈ winners L x := f.slice.sub h.sphere h.wins

theorem target : Target L (winners L x) x i (key L x y i).2 (Z (key L x y i)) :=
  f.aims.base i (h.label f) _

omit [Nonempty α] in
theorem unit : ‖direction (y-x)‖ = 1 :=
  dir_unit (by rw [← dist_eq_norm,h.sphere]; exact f.slice.pos)

omit [Nonempty α] f in
theorem at_center : x + t • direction (y-x) = y := by
  rw [← h.sphere,dist_eq_norm,dir_scale,add_sub_cancel]

theorem shared (m : j ∈ winners L x) (ij : i ≠ j) (a : (L i).foot x = (L j).foot x)
    (p : 0 < s) (q : s ≤ 1) :
    |inner ℝ (L j).u (rawSpoke L x Z y i s)| <
      sign (key L x y i).2 * inner ℝ (L i).u (rawSpoke L x Z y i s) := by
  have g : |inner ℝ (L j).u (y-x)| ≤ |inner ℝ (L i).u (y-x)| := by
    by_contra! e
    exact ((foot_compare a.symm).mpr e).not_ge ((exact_winners _ _).win h.wins j)
  have w : |inner ℝ (L j).u (direction (y-x))| ≤
      sign (key L x y i).2 * inner ℝ (L i).u (direction (y-x)) := by
    rw [key_shared (fun b => b _ m ij a)]
    simp only [direction,real_inner_smul_right,abs_mul]
    exact mul_le_mul_of_nonneg_left g (abs_nonneg _)
  have b := (h.target f).shared j m ij a
  rw [rawSpoke,chord_dot,chord_dot,mul_add,mul_left_comm _ (1-s),mul_left_comm _ s]
  exact (abs_combo (sub_nonneg.mpr q) p.le).trans_lt
    (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left w (sub_nonneg.mpr q))
      (mul_lt_mul_of_pos_left b p))

theorem other (m : j ∈ winners L x) (a : (L i).foot x ≠ (L j).foot x)
    (p : 0 < s) (q : s ≤ 1) :
    0 < ‖rawSpoke L x Z y i s‖ * slope L x i j t (ray L x Z y i s) := by
  have u := (exact_winners L x).tie (h.label f) m
  have b := slope_eq u t (direction (y-x))
  rw [h.at_center] at b
  have e : 0 ≤ slope L x i j t (direction (y-x)) :=
    nonneg_of_mul_nonneg_right (b ▸ sub_nonneg.mpr ((exact_winners _ _).win h.wins j)) f.slice.pos
  exact chord_wins (h.unit f) (h.target f).unit p q f.slice.pos.le e
    (f.aims.small i (h.label f) _ j m a)

theorem strict (m : j ∈ winners L x) (ij : i ≠ j) (p : 0 < s) (q : s ≤ 1) :
    (L j).score (x+t • ray L x Z y i s) < (L i).score (x+t • ray L x Z y i s) := by
  by_cases a : (L i).foot x = (L j).foot x
  · have g := (h.shared f m ij a p q).trans_le (signed_le _ _)
    have n : 0 < ‖rawSpoke L x Z y i s‖ := by
      apply norm_pos_iff.mpr
      intro e
      simp [e] at g
    rw [foot_compare a,add_sub_cancel_left,ray,direction]
    simp only [real_inner_smul_right,abs_mul]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left g (abs_pos.mpr (inv_ne_zero n.ne')))
      (abs_pos.mpr f.slice.pos.ne')
  · rw [← sub_pos,slope_eq ((exact_winners L x).tie (h.label f) m)]
    exact mul_pos f.slice.pos (pos_of_mul_pos_right (h.other f m a p q) (norm_nonneg _))

end Spoke

end Voronoi.Arbitrary
