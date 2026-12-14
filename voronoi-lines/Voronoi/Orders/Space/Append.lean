import Voronoi.Orders.Space.Cells

/-!
# Putting the distant interval after all the inner ones
-/

namespace Voronoi.Orders.Space

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] [LinearOrder ι]
variable {S : Finset E} {T U : Finset ι} {V : ι → Finset E}
variable {f : NetTree S} {r : E → ℕ} {a b k n t u D : ℕ} {K R : ℝ}

/-- The center is a point in one of the selected sets. The core and
every annulus contain entire sets of the list. -/
def Selected (T : Finset ι) (V : ι → Finset E) (k : ℕ) (K R : ℝ) :=
  ∃ y ∈ T.biUnion V, ∃ d : Annuli k K, d.core ≤ R ∧ (∀ t, d.hi t ≤ R) ∧
    (∃ i ∈ T, ∀ x ∈ V i, dist x y ≤ d.core) ∧
    ∀ t, ∃ i ∈ T, ∀ x ∈ V i, dist x y ∈ Set.Icc (d.lo t) (d.hi t)

omit [LinearOrder ι] in
theorem append {w : ℝ} (p : 0 < K) (near : Selected U V k K w) (s : U ⊆ T)
    (h : w ≤ R) (all : ∀ i ∈ T, (V i).Nonempty) (sm : width (T.biUnion V) ≤ R)
    (far : ∀ y, ∃ i ∈ T, ∀ x ∈ V i, K*w ≤ dist x y) :
    Selected T V (k+1) K R := by
  obtain ⟨y,m,d,c,b,⟨j,hj,g⟩,a⟩ := near
  have my : y ∈ T.biUnion V := biUnion_subset_biUnion_of_subset_left _ s m
  have e (i) (hi : i ∈ T) (x) (hx : x ∈ V i) : dist x y ≤ R :=
    (dist_le (mem_biUnion.mpr ⟨i,hi,hx⟩) my).trans sm
  obtain ⟨i,l,u⟩ := far y
  obtain ⟨x,hx⟩ := all i l
  let L : Fin (k+1) → ℝ := Fin.snoc (α:=fun _ => ℝ) d.lo (K*w)
  let H : Fin (k+1) → ℝ := Fin.snoc (α:=fun _ => ℝ) d.hi R
  let d' : Annuli (k+1) K :=
    { core := d.core
      lo := L
      hi := H
      core_pos := d.core_pos
      lo_pos := by
        intro t
        cases t using Fin.lastCases with
        | last => simpa [L] using mul_pos p (d.core_pos.trans_le c)
        | cast t => simpa [L] using d.lo_pos t
      valid := by
        intro t
        cases t using Fin.lastCases with
        | last => simpa [L,H] using (u x hx).trans (e i l x hx)
        | cast t => simpa [L,H] using d.valid t
      near := by
        intro t
        cases t using Fin.lastCases with
        | last => simpa [L] using mul_le_mul_of_nonneg_left c p.le
        | cast t => simpa [L] using d.near t
      gaps := by
        intro t v tv
        cases t using Fin.lastCases with
        | last => exact ((Fin.le_last v).not_gt tv).elim
        | cast t =>
          cases v using Fin.lastCases with
          | last => simpa [L,H] using mul_le_mul_of_nonneg_left (b t) p.le
          | cast v => simpa [L,H] using d.gaps (Fin.castSucc_lt_castSucc_iff.mp tv) }
  refine ⟨y,my,d',c.trans h,?_,⟨j,s hj,g⟩,?_⟩
  · intro t
    change H t ≤ R
    cases t using Fin.lastCases with
    | last => simp [H]
    | cast t => simpa [H] using (b t).trans h
  · intro t
    change ∃ i ∈ T, ∀ x ∈ V i, dist x y ∈ Set.Icc (L t) (H t)
    cases t using Fin.lastCases with
    | last =>
      refine ⟨i,l,fun z hz => ?_⟩
      simp only [L,H,Fin.snoc_last]
      exact ⟨u z hz,e _ l z hz⟩
    | cast t =>
      obtain ⟨q,hq,v⟩ := a t
      exact ⟨q,s hq,fun z hz => by simpa [L,H] using v z hz⟩

end
end Voronoi.Orders.Space
