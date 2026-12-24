import Voronoi.Spacing.Extreme

/-!
# Choosing separated annuli in a real order
-/

namespace Voronoi.Spacing

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {ι : Type} [LinearOrder ι] {T U W : Finset ι}
variable {V : ι → Finset ℝ} {a b k n m h : ℕ} {K R L H w x y z : ℝ} {i j : ι}

def needed (K : ℝ) : ℕ → ℕ
  | 0 => 1
  | k+1 => many K (needed K k)

theorem choose (h : Ordered T V) (p : 0 < K) (l : needed K k ≤ T.card)
    (r : 0 < R) (size : width (T.biUnion V) ≤ R) : Selected T V k K R := by
  induction k generalizing T R with
  | zero =>
    obtain ⟨i,u⟩ := card_pos.mp (show 0 < T.card from l)
    obtain ⟨y,v⟩ := h.full i u
    have my : y ∈ T.biUnion V := mem_biUnion.mpr ⟨i,u,v⟩
    let d : Annuli 0 K :=
      ⟨R,Fin.elim0,Fin.elim0,r,fun j => Fin.elim0 j,fun j => Fin.elim0 j,
        fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    exact ⟨y,my,d,le_rfl,fun j => Fin.elim0 j,⟨i,u,fun _ e =>
      (dist_le (mem_biUnion.mpr ⟨i,u,e⟩) my).trans size⟩,fun j => Fin.elim0 j⟩
  | succ k ih =>
    rw [needed] at l
    obtain ⟨U,sub,n,w,pw,b,q⟩ := shrink h p l
    have t := (monotone (biUnion_subset_biUnion_of_subset_left _ sub)).trans size
    refine Orders.Space.append p (ih (h.sub sub) n (lt_min r pw) (le_min t b))
      sub (min_le_left ..) h.full size ?_
    intro z
    obtain ⟨i,v,u⟩ := q z
    exact ⟨i,v,fun x a => (mul_le_mul_of_nonneg_left (min_le_right ..) p.le).trans (u x a)⟩

end
end Voronoi.Spacing
