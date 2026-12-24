import Voronoi.Spacing.Middle

/-!
# An outer interval separated from a dense inner sublist
-/

namespace Voronoi.Spacing

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {ι : Type} [LinearOrder ι] {T U W : Finset ι}
variable {V : ι → Finset ℝ} {a b k n m h : ℕ} {K R L H w x y z : ℝ} {i j : ι}

def many (K : ℝ) (m : ℕ) := bins K*(m+1)+3

theorem shrink (q : Ordered T V) (p : 0 < K) (h : many K m ≤ T.card) :
    ∃ U ⊆ T, m ≤ U.card ∧ ∃ w > 0, width (U.biUnion V) ≤ w ∧
      ∀ y, ∃ i ∈ T, ∀ x ∈ V i, K*w ≤ dist x y := by
  unfold many at h
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp (show 1 < T.card by omega)
  let a := T.min' ⟨i,hi⟩
  let b := T.max' ⟨j,hj⟩
  have ha : a ∈ T := min'_mem ..
  have hb : b ∈ T := max'_mem ..
  have lt : a < b := T.min'_lt_max' hi hj d
  let L := (V a).max' (q.full _ ha)
  let H := (V b).min' (q.full _ hb)
  have pl : L ∈ V a := max'_mem ..
  have ph : H ∈ V b := min'_mem ..
  have v := q.step ha hb lt _ pl _ ph
  let w := (H-L)/(2*K)
  have pw : 0 < w := div_pos (sub_pos.mpr v) (by positivity)
  have g : H-L = 2*K*w := (mul_div_cancel₀ _ (by positivity : 2*K ≠ 0)).symm
  let B := (T.erase a).erase b
  have sub : B ⊆ T := (erase_subset ..).trans (erase_subset ..)
  have n : bins K*(m+1) < B.card := by
    have := keep T a
    have := keep (T.erase a) b
    unfold B
    omega
  have s (z) (u : z ∈ B) (x) (hx : x ∈ V z) : L ≤ x ∧ x ≤ H := by
    obtain ⟨nb,k⟩ := mem_erase.mp u
    obtain ⟨na,mz⟩ := mem_erase.mp k
    exact ⟨(q.step ha mz (lt_of_le_of_ne (T.min'_le z mz) (Ne.symm na)) _ pl x hx).le,
      (q.step mz hb (lt_of_le_of_ne (T.le_max' z mz) nb) x hx _ ph).le⟩
  obtain ⟨U,u,c,x⟩ := fit (q.sub sub) pw g s n
  refine ⟨U,u.trans sub,c,w,pw,x,?_⟩
  intro y
  rcases le_total (2*y) (L+H) with r|r
  · refine ⟨b,hb,fun x hx => ?_⟩
    have t : H ≤ x := min'_le _ _ hx
    rw [Real.dist_eq]
    exact (show K*w ≤ x-y by linarith only [t,r,g]).trans (le_abs_self _)
  refine ⟨a,ha,fun x hx => ?_⟩
  have t : x ≤ L := le_max' _ _ hx
  rw [dist_comm,Real.dist_eq]
  exact (show K*w ≤ y-x by linarith only [t,r,g]).trans (le_abs_self _)

end
end Voronoi.Spacing
