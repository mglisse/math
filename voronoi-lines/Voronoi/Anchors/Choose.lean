import Voronoi.Anchors.Scale

/-!
# Spatial selection for whole groups of feet
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

open Voronoi.Orders.Space

variable {E ι : Type} [MetricSpace E] [LinearOrder ι]
variable {S : Finset E} {T U : Finset ι} {V W : ι → Finset E}
variable {f : Grid S} {r : E → ℕ} {a b k n t u D cap : ℕ} {K R : ℝ}

def amount (cap D : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let m := amount cap D k + 2
           m + D*2*(m+2+cap)

theorem annuli (h : Ranks f 0 r) (v : Rows f r T V W cap)
    (p : 0 < K) (pack : Packing E (64*K+2) D)
    (b : amount cap D k ≤ T.card) (pos : 0 < R) (size : width (T.biUnion V) ≤ R) :
    Selected T V k K R := by
  induction k generalizing R T with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card from b)
    obtain ⟨y,m⟩ := v.full i hi
    have my : y ∈ T.biUnion V := mem_biUnion.mpr ⟨i,hi,m⟩
    let d : Annuli 0 K :=
      ⟨R,Fin.elim0,Fin.elim0,pos,fun j => Fin.elim0 j,fun j => Fin.elim0 j,
        fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    exact ⟨y,my,d,le_rfl,fun j => Fin.elim0 j,⟨i,hi,fun _ e =>
      (dist_le (mem_biUnion.mpr ⟨i,hi,e⟩) my).trans size⟩,fun j => Fin.elim0 j⟩
  | succ k ih =>
    let m := amount cap D k + 2
    change m + D*2*(m+2+cap) ≤ _ at b
    have pm : 1 < m := by unfold m; omega
    obtain ⟨t,z,many,sm⟩ := find_scale f v pm (by omega)
    let U := allIn f T V (t+1) z
    have sub : U ⊆ T := filter_subset _ _
    have small : U.biUnion V ⊆ S.filter (fun x => f.point (t+1) x = z) := by
      intro x hx
      obtain ⟨i,hi,m⟩ := mem_biUnion.mp hx
      exact mem_filter.mpr ⟨v.inside _ (sub hi) m,(mem_filter.mp hi).2 _ m⟩
    let w := min R (64*f.scale t)
    have pw : 0 < w := lt_min pos (mul_pos (by norm_num) (f.pos _))
    have cap : width (U.biUnion V) ≤ w := by
      apply le_min
      · exact (monotone (biUnion_subset_biUnion_of_subset_left _ sub)).trans size
      · apply (monotone small).trans
        apply width_le (mul_nonneg (by norm_num) (f.pos _).le)
        intro x hx y hy
        obtain ⟨mx,ex⟩ := mem_filter.mp hx
        obtain ⟨my,ey⟩ := mem_filter.mp hy
        have a := f.near (t+1) x mx
        have b := f.near (t+1) y my
        rw [ex,f.step] at a
        rw [ey,f.step] at b
        linarith only [a,b,dist_triangle_left x y z]
    have a := ih (v.sub sub) ((Nat.le_add_right _ _).trans many) pw cap
    refine Orders.Space.append p a sub (min_le_left _ _) v.full size (fun y => ?_)
    obtain ⟨i,hi,g⟩ := outside h v pack sm (by omega) y
    exact ⟨i,hi,fun x hx =>
      (mul_le_mul_of_nonneg_left (min_le_right _ _) p.le).trans (g x hx)⟩

end
end Voronoi.Anchors
