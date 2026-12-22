import Voronoi.Breadth.Intervals

/-!
# Selecting an inner pair of steps and a sequence of outer steps
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {ι : Type} [LinearOrder ι]
variable {T U : Finset ι} {V : ι → Finset ℝ} {a b k n t u D : ℕ} {K R w : ℝ}

def amount (D : ℕ) : ℕ → ℕ
  | 0 => 2
  | k+1 => amount D k + D*(amount D k+2) + 1

theorem many (D k : ℕ) : 1 < amount D k := by
  induction k with
  | zero => exact Nat.lt_succ_self _
  | succ k h => rw [amount]; omega

theorem Down.positive (v : Down T V) (size : 1 < T.card) :
    0 < width (T.biUnion V) := by
  obtain ⟨i,m,j,n,e⟩ := one_lt_card.mp size
  obtain ⟨x,a⟩ := v.full i m
  obtain ⟨y,b⟩ := v.full j n
  have ne : x ≠ y := by
    rcases lt_or_gt_of_ne e with l|l
    · exact (v.less _ m _ n l _ a _ b).ne'
    exact (v.less _ n _ m l _ b _ a).ne
  exact (dist_pos.mpr ne).trans_le (dist_le (mem_biUnion.mpr ⟨i,m,a⟩) (mem_biUnion.mpr ⟨j,n,b⟩))

theorem Down.select (v : Down T V) (p : 0 < K) (pack : Packing ℝ K D)
    (size : amount D k ≤ T.card) : Selected T V k K (width (T.biUnion V)) := by
  induction k generalizing T with
  | zero =>
    have large := (many D 0).trans_le size
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨y,m⟩ := v.full i hi
    have my : y ∈ T.biUnion V := mem_biUnion.mpr ⟨i,hi,m⟩
    let d : Annuli 0 K :=
      ⟨_,Fin.elim0,Fin.elim0,v.positive large,fun j => Fin.elim0 j,fun j => Fin.elim0 j,
        fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    exact ⟨y,my,d,le_rfl,fun j => Fin.elim0 j,⟨i,hi,fun _ e =>
      dist_le (mem_biUnion.mpr ⟨i,hi,e⟩) my⟩,fun j => Fin.elim0 j⟩
  | succ k ih =>
    rw [amount] at size
    let B := T.powerset.filter (fun U => amount D k ≤ U.card)
    have h : B.Nonempty := ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl T),by omega⟩⟩
    obtain ⟨U,m,g⟩ := exists_min_image B (fun U => width (U.biUnion V)) h
    obtain ⟨u,b⟩ := mem_filter.mp m
    have s := mem_powerset.mp u
    have w := v.sub s
    have l := w.positive ((many D k).trans_le b)
    exact append p (ih w b) s (monotone (biUnion_subset_biUnion_of_subset_left _ s))
      v.full le_rfl (v.outside (n:=amount D k) l pack (by omega)
        (fun _ z r => g _ (mem_filter.mpr ⟨mem_powerset.mpr z,r⟩)))

end
end Voronoi.Breadth
