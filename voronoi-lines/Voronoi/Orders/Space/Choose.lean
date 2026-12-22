import Voronoi.Orders.Space.Append

/-!
# Selecting separated annuli by induction on their number
-/

namespace Voronoi.Orders.Space

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] [LinearOrder ι]
variable {S : Finset E} {T U : Finset ι} {V : ι → Finset E}
variable {f : NetTree S} {r : E → ℕ} {a b k n t u D : ℕ} {K R : ℝ}

def need (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let m := need D k + 2
           m + D*2*(m+2)

theorem choose (h : Compatible (roundCells f) 0 r) (v : Intervals S r T V)
    (p : 0 < K) (pack : Packing E (8*K+2) D)
    (b : need D k ≤ T.card) (pos : 0 < R) (size : width (T.biUnion V) ≤ R) :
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
    let m := need D k + 2
    change m + D*2*(m+2) ≤ _ at b
    have pm : 1 < m := by unfold m; omega
    obtain ⟨t,z,many,sm⟩ := scale_exists (roundCells f) v pm (by omega)
    let U := entire (roundCells f) T V (t+1) z
    have sub : U ⊆ T := filter_subset _ _
    have small : U.biUnion V ⊆ f.cell S (t+1) z := by
      intro x hx
      obtain ⟨i,hi,m⟩ := mem_biUnion.mp hx
      exact f.mem.mpr ⟨v.inside _ (sub hi) m,(mem_filter.mp hi).2 _ m⟩
    let w := min R (8*f.scale t)
    have pw : 0 < w := lt_min pos (mul_pos (by norm_num) (f.pos _))
    have cap : width (U.biUnion V) ≤ w := by
      apply le_min
      · exact (monotone (biUnion_subset_biUnion_of_subset_left _ sub)).trans size
      · exact (monotone small).trans ((f.small Subset.rfl z).trans_eq (by rw [f.double]; ring))
    have a := ih (v.sub sub) ((Nat.le_add_right _ _).trans many) pw cap
    refine append p a sub (min_le_left _ _) v.full size (fun y => ?_)
    obtain ⟨i,hi,g⟩ := far h v pack sm (by omega) y
    exact ⟨i,hi,fun x hx =>
      (mul_le_mul_of_nonneg_left (min_le_right _ _) p.le).trans (g x hx)⟩

theorem ordered (S : Finset E) (p : 0 < K) (pack : Packing E (8*K+2) D) (k : ℕ) :
    ∃ r : E → ℕ, Set.InjOn r (↑S : Set E) ∧
      ∀ V : Fin (need D k) → Finset E, Intervals S r univ V →
        Selected univ V k K (width S + 1) := by
  obtain ⟨f⟩ := NetTree.exists_on S
  obtain ⟨r,h⟩ := ranks f
  refine ⟨r,h.inj,fun V v => choose h v p pack ?_ ?_ ?_⟩
  · simp
  · exact add_pos_of_nonneg_of_pos (nonneg S) one_pos
  · have s : univ.biUnion V ⊆ S := biUnion_subset.mpr v.inside
    exact (monotone s).trans (le_add_of_nonneg_right zero_le_one)

end
end Voronoi.Orders.Space
