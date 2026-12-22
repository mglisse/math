import Voronoi.Forks.Tree

/-!
# Intervals along a branch remain spatially close
-/

namespace Voronoi.Forks

open Finset Exponent
open scoped Classical
noncomputable section

variable {ι : Type} {M N : Finset (Finset ι)} {i j k : Finset ι}
variable {Q : Finset ι → ι → R3} {d t : Finset ι → ℝ} {K : ℝ} {n m : ℕ}

variable {x y : ι}

theorem close_contact (e : Local.Close Q d i j) (u : x ∈ i) (v : y ∈ j) :
    ‖Q j y - Q i x‖ ≤ 1024*d j := by
  rw [← dist_eq_norm]
  exact (Metric.dist_le_diam_of_mem (((i.finite_toSet.image (Q i)).union
      (j.finite_toSet.image (Q j))).isBounded)
    (.inr (Set.mem_image_of_mem _ v)) (.inl (Set.mem_image_of_mem _ u))).trans e

/-- Keeping the difference of diameters makes the distance allowance additive. -/
structure Below (Q : Finset ι → ι → R3) (d t : Finset ι → ℝ)
    (i j : Finset ι) : Prop where
  di : 0 < d i
  tj : 0 < t j
  mem : j.Nonempty
  grows : 4096*d i ≤ d j
  drops : 4096*t j ≤ t i
  near : ∀ x ∈ i, ∀ y ∈ j, ‖Q j y-Q i x‖ ≤ 2048*(d j-d i)

theorem below (e : Local.Close Q d i j) (p : 0 < d i) (q : 0 < t j)
    (m : j.Nonempty) (a : 4096*d i ≤ d j) (b : 4096*t j ≤ t i) :
    Below Q d t i j :=
  ⟨p,q,m,a,b,fun _ x _ y => by linarith only [close_contact e x y,p,a]⟩

theorem Below.trans (u : Below Q d t i j) (v : Below Q d t j k) : Below Q d t i k := by
  refine ⟨u.di,v.tj,v.mem,by linarith only [u.grows,v.grows,v.di],
    by linarith only [u.drops,v.drops,u.tj],?_⟩
  intro x hx z hz
  obtain ⟨y,hy⟩ := u.mem
  linarith only [v.near _ hy _ hz,u.near _ hx _ hy,
    norm_sub_le_norm_sub_add_norm_sub (Q k z) (Q j y) (Q i x)]

theorem Below.apart (v : Below Q d t i j) (a : ℝ) (b : ℝ)
    (p : d i = t i*a) (r : d j = t j*b) :
    16777216*a ≤ b := by
  have t₀ : 0 < t i := by linarith only [v.drops,v.tj]
  have z : 0 < a := pos_of_mul_pos_right (p ▸ v.di : 0 < t i*a) t₀.le
  apply le_of_mul_le_mul_left _ v.tj
  linarith only [v.grows,mul_le_mul_of_nonneg_right v.drops z.le,p,r]

end
end Voronoi.Forks
