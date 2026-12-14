import Voronoi.Width.Bearing

/-!
# Reading a height band from the distance between two marked normals
-/

namespace Voronoi.Width

open Finset Exponent Exponent.Count Nearest
open scoped Classical
noncomputable section

variable {χ : Option ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q k n m b l : ℕ} {S : Sample E χ} {N : E}
variable {p : Polar.Test E q χ} {H K D : ℝ} {i j : Finset S.label}
variable {X : Finset S.label → E} {g : Finset S.label → Finset S.label}

namespace Scene
variable (s : Scene p H S X g)
include s

theorem vertical (hj : j ∈ S.M) {U : Finset (Finset S.label)} (sub : U ⊆ S.M)
    (low : ∀ i ∈ U, dist (V S X g i) (V S X g j) ≤ cut p * width S i) :
    Axis (S.within U sub) (X (g j)) (radius p) :=
  ⟨s.base.unit _ (s.net.mem _ hj),fun _ h => s.close (sub h) hj (low _ h)⟩

theorem on_band (hj : j ∈ S.M) {U : Finset (Finset S.label)} (sub : U ⊆ S.M)
    (low : ∀ i ∈ U, dist (V S X g i) (V S X g j) ≤ cut p * width S i) :
    Tall.Band (S.within U sub) (X (g j)) (2*radius p) := by
  have a := s.vertical hj sub low
  have large := big p
  have b := s.cap
  have c := le_trans (show 2*radius p ≤ 8*radius p by linarith only [large]) b
  refine ⟨a.unit,by linarith only [large],fun _ h => s.band _ (sub h),?_,?_⟩
  · intro i hi
    have d := mul_le_mul_of_nonneg_left (s.band _ (sub hi)).1
      (by linarith only [large,b] : 0 ≤ H)
    have h : H*S.d i ≤ 2*S.Z (X (g j)) i := a.small (s.base.data.sub sub) c hi
    change 2*(2*radius p) ≤ S.Z (X (g j)) i
    linarith only [h,b,d]
  · intro i hi x hx
    have u : radius p * S.d i ≤ 2*radius p :=
      by linarith only [mul_le_mul_of_nonneg_left (s.band _ (sub hi)).2 (by linarith only [large] : 0 ≤ radius p)]
    have f := a.data _ hi _ hx
    exact ⟨le_rfl,f.hor.trans u,f.foot.trans u,
      f.tilt.trans (div_le_div_of_nonneg_right u (a.alt hi).le)⟩

theorem altitude (hi : i ∈ S.M) (hj : j ∈ S.M) {t : ℝ} (e : t = dist (V S X g i) (V S X g j))
    (pt : 0 < t) (low : t ≤ cut p * width S i) :
    1/8 ≤ t * S.Z (X (g j)) i ∧ t * S.Z (X (g j)) i ≤ 4*cut p := by
  subst t
  let U := ({i} : Finset (Finset S.label))
  have sub : U ⊆ S.M := singleton_subset_iff.mpr hi
  have a := s.vertical hj sub (fun y hy => (mem_singleton.mp hy).symm ▸ low)
  have c : 2*radius p ≤ H := by linarith only [big p,s.cap]
  have z : S.r i /2 ≤ S.Z (X (g j)) i ∧ S.Z (X (g j)) i ≤ 2*S.r i :=
    a.comparable (s.base.data.sub sub) c (mem_singleton_self _)
  have b := (s.ratio hi hj pt).1
  have r := S.positive_r i hi
  have m := s.band i hi
  unfold width at b low
  rw [div_le_iff₀ r] at b
  rw [← mul_div_assoc,le_div_iff₀ r] at low
  have pd : 0 ≤ cut p := by linarith only [pos_cut p]
  exact ⟨by linarith only [b,m.1,mul_le_mul_of_nonneg_left z.1 pt.le],
    by linarith only [low,mul_le_mul_of_nonneg_left m.2 pd,mul_le_mul_of_nonneg_left z.2 pt.le]⟩

end Scene

end
end Voronoi.Width
