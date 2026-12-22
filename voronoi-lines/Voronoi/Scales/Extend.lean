import Voronoi.Scales.Profile

/-!
# Changing the scale law outside the observed range
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Exponent.Spatial Anchors
open scoped Classical
noncomputable section

variable {α ι : Type} {a : ℝ → ℝ} {K L B C D E R r s t u v b c d h k w δ ε η θ τ : ℝ}
variable {X Y Z U V N Q O : R3} {A : Finset R3} {g : Grid A} {l m n i j : ℕ}

/-- Clamp a(t) between two multiples of t. -/
def extend (a : ℝ → ℝ) (r s : ℝ) (t : ℝ) := min (s*t) (max (r*t) (a t))

theorem full (p : Law K a) (l : 0 < r) (u : r ≤ s) :
    Full (max 2 K) (extend a r s) := by
  have ps := l.trans_le u
  have pos : 0 < max 2 K := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  refine ⟨⟨fun t pt => lt_min (mul_pos ps pt) (lt_max_of_lt_left (mul_pos l pt)),?_,?_⟩,?_,?_⟩
  · intro t w pt h
    exact min_le_min (mul_le_mul_of_nonneg_left h ps.le)
      (max_le_max (mul_le_mul_of_nonneg_left h l.le) (p.mono pt h))
  · intro t pt
    unfold extend
    rw [mul_min_of_nonneg _ _ pos.le,mul_max_of_nonneg _ _ pos.le]
    have x (b : ℝ) (pb : 0 < b) : b*(2*t) ≤ max 2 K*(b*t) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left ..) (mul_pos pb pt).le
    exact min_le_min (x s ps) (max_le_max (x r l) ((p.twice pt).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (p.pos pt).le)))
  · intro b h
    exact ⟨b/s,div_pos h ps,(min_le_left ..).trans_eq (mul_div_cancel₀ _ ps.ne')⟩
  intro b h
  have t := div_pos h l
  have z : b ≤ r*(b/r) := (mul_div_cancel₀ _ l.ne').ge
  exact ⟨b/r,t,le_min (z.trans (mul_le_mul_of_nonneg_right u t.le)) (le_max_of_le_left z)⟩

theorem on_finite (p : Law K a) (T : Finset ℝ) (h : ∀ t ∈ T, 0 < t) :
    ∃ a', Full (max 2 K) a' ∧ ∀ t ∈ T, a' t = a t := by
  let S := insert 1 (T.image fun t => a t/t)
  have ne : S.Nonempty := ⟨1,mem_insert_self ..⟩
  have l : 0 < S.min' ne := by
    rcases mem_insert.mp (S.min'_mem ne) with q|q
    · exact q ▸ (by norm_num : (0:ℝ) < 1)
    obtain ⟨t,m,w⟩ := mem_image.mp q
    exact w ▸ div_pos (p.pos (h _ m)) (h _ m)
  refine ⟨_,full p l (S.min'_le _ (S.max'_mem ne)),?_⟩
  intro t m
  have g : a t/t ∈ S := mem_insert_of_mem (mem_image_of_mem _ m)
  exact (min_eq_right ((max_eq_right ((le_div_iff₀ (h _ m)).mp (S.min'_le _ g))).trans_le
    ((div_le_iff₀ (h _ m)).mp (S.le_max' _ g)))).trans
      (max_eq_right ((le_div_iff₀ (h _ m)).mp (S.min'_le _ g)))

end
end Voronoi.Scales
