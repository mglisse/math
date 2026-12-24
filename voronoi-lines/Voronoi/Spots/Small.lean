import Voronoi.Spots.Select

/-!
# A bounded palette for unions of fine cells
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors Orders.Space
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {S : Finset E} {f : Grid S}
variable {x y z : E} {v u t k s D a : ℕ} {K R ε : ℝ} {w : E → ℕ}
variable {b : ℕ → E → Bool} {V : ι → Finset E} {T U : Finset ι}


variable {W : Finset E} {i : ι}

theorem padded (a : f.Padded W (width W)) (d : 0 < width W) :
    ∃ t, 0 < t ∧ f.scale t ≤ 128 * width W ∧
      ∀ x ∈ W, ∀ y ∈ W, f.point t x = f.point t y := by
  obtain ⟨t,l,p⟩ := a
  refine ⟨t,?_,l,p⟩
  apply Nat.pos_of_ne_zero
  rintro rfl
  apply d.not_ge
  apply width_le le_rfl
  intro x hx y hy
  have q := p _ hx _ hy
  rw [f.first,f.first] at q
  rw [q,dist_self]

def fine (f : Grid S) (k s u : ℕ) (W : Finset E) :=
  W.image (f.point (layer k s u))

def options (f : Grid S) (k s u : ℕ) (z : E) :=
  (fine f k s u (S.filter fun x => f.point (layer k s (u+1)) x = z)).powerset

theorem options_bound (small : s < k) (p : Packing E (2*16^k+2) D) :
    (options f k s u z).card ≤ 2^(D*2) := by
  rw [options,card_powerset]
  apply Nat.pow_le_pow_right (by decide)
  refine grid_count f p _ z (filter_subset _ _) ?_
  intro x m
  have d := f.near (layer k s (u+1)) x (mem_filter.mp m).1
  rw [(mem_filter.mp m).2,dist_comm] at d
  have e := f.grow (layer_step small u).2
  rw [grid_growth] at e
  linarith only [e,d]

theorem fine_mem (m : W ⊆ S) (always : ∀ x ∈ W, f.point (layer k s (u+1)) x = z) :
    fine f k s u W ∈ options f k s u z :=
  mem_powerset.mpr (image_mono _ (fun _ hx => mem_filter.mpr ⟨m hx,always _ hx⟩))

def encode (A : Finset (Finset E)) (W : Finset E) :=
  if h : W ∈ A then (A.equivFin ⟨W,h⟩).val else 0

omit [MetricSpace E] in
theorem encode_lt {A : Finset (Finset E)} (h : W ∈ A) : encode A W < A.card := by
  rw [encode,dif_pos h]
  exact Fin.isLt _

omit [MetricSpace E] in
theorem encode_inj {A : Finset (Finset E)} {U : Finset E} (h : W ∈ A) (m : U ∈ A)
    (e : encode A W = encode A U) : W = U := by
  rw [encode,dif_pos h,encode,dif_pos m] at e
  exact congrArg Subtype.val (A.equivFin.injective (Fin.ext e))

theorem close (hx : x ∈ S) (m : W ⊆ S) (large : 512 ≤ 16^k * ε)
    (l : f.scale (layer k s (u+1)) ≤ 128 * width W)
    (a : f.point (layer k s u) x ∈ fine f k s u W) :
    ∃ y ∈ W, dist x y ≤ ε * width W := by
  obtain ⟨y,h,g⟩ := mem_image.mp a
  refine ⟨y,h,?_⟩
  cases u with
  | zero =>
    rw [layer,f.first,f.first] at g
    rw [g,dist_self]
    have p : 0 < ε := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ) < 512) large)
      (by positivity)
    exact mul_nonneg p.le (Spatial.nonneg _)
  | succ u =>
    have a := f.near (layer k s (u+1)) _ (m h)
    rw [g] at a
    have e : layer k s (u+1+1) = layer k s (u+1) + k := by
      simp only [layer,Nat.succ_mul,add_assoc]
    rw [e,grid_growth] at l
    have j : 4*f.scale (layer k s (u+1)) ≤ ε * width W := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (16:ℝ)^k)
      linarith only [l,mul_le_mul_of_nonneg_right large (Spatial.nonneg W)]
    linarith only [j,a,f.near (layer k s (u+1)) _ hx,
      dist_triangle_left x y (f.point (layer k s (u+1)) x)]

end
end Voronoi.Spots
