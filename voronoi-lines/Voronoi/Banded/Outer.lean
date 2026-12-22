import Voronoi.Banded.High

/-!
# Recovering disjoint intervals on the group axis
-/

namespace Voronoi.Banded

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {g : Finset S.label → ℕ} {scale : ℕ → ℝ}

namespace Plan.Trial
variable {p : Plan S}

variable (B : p.Trial R H b K)

theorem signed (o : 16 ≤ K) (w : p.Wide R) (large : ∀ k, R ≤ B.A.lo k) (s : F ⊆ H)
    (close : ∀ e ∈ F, dist (B.start e) t ≤ B.A.core)
    (f : Fin (m+1) ↪o Fin b)
    (same : ∀ e ∈ F, ∀ i, decide (t ≤ B.value e (f i)) = a) :
    Many (F.image labels) (contract p.group (occurrences S.M)) m := by
  have cmp (i j) (l : i < j) (e) (u : e ∈ F) (z) (v : z ∈ F) :
      |B.value e (f i) - t| < |B.value z (f j) - t| := by
    rw [← Real.dist_eq,← Real.dist_eq]
    exact lt_of_le_of_lt (B.index_range w large (s u) _ (close _ u)).2
      ((B.gap o (f.strictMono l)).trans_le (B.index_range w large (s v) _ (close _ v)).1)
  cases a
  · have neg (e) (u : e ∈ F) (i) : B.value e (f i) < t := by simpa using same e u i
    refine B.ordered w s (fun i => f i.rev.castSucc) ?_
    intro i j l e u z v
    have d := cmp _ _ (Fin.castSucc_lt_castSucc_iff.mpr (Fin.rev_lt_rev.mpr l)) z v e u
    rw [abs_of_neg (sub_neg.mpr (neg _ v _)),abs_of_neg (sub_neg.mpr (neg _ u _))] at d
    linarith only [d]
  have pos (e) (u : e ∈ F) (i) : t ≤ B.value e (f i) := by simpa using same e u i
  refine B.ordered w s (fun i => f i.castSucc) ?_
  intro i j l e u z v
  have d := cmp _ _ (Fin.castSucc_lt_castSucc_iff.mpr l) e u z v
  rw [abs_of_nonneg (sub_nonneg.mpr (pos _ u _)),abs_of_nonneg (sub_nonneg.mpr (pos _ v _))] at d
  linarith only [d]

/-- We can pay directly for a graph of reference vertices. Its projection
to the original labels determines the interval hypothesis. -/
theorem outer_graph (o : 16 ≤ K) (w : p.Wide R) (large : ∀ k, R ≤ B.A.lo k)
    (pack : Spatial.Packing ℝ (2+1) n)
    (many : Fintype.card Bool * m < b)
    (test : ∀ F ⊆ H, Many (F.image labels) (contract p.group (occurrences S.M)) m → Cheap F (L*C)) :
    Cheap H (L*C*(2*(Fintype.card Bool)^b)*(2*(n*2))) := by
  have near : incident H B.start (2*B.A.core) := by
    intro a e u z v h
    exact (p.low R (site e a) _ _).trans (B.same_end u v h)
  refine boxes B.A.core_pos pack near ?_
  rintro F s ⟨z,h⟩ l
  let t := B.start z
  refine words (fun e k => decide (t ≤ B.value e k)) many ?_
  rintro V r ⟨x,hx⟩ f g
  exact test V (r.trans s)
    (B.signed (a:=decide (t ≤ B.value x (f 0))) o w large (r.trans s)
      (fun e u => l _ (r u) _ h) f (fun e u i => g e u x hx i 0))

theorem outer (o : 16 ≤ K) (w : p.Wide R) (large : ∀ k, R ≤ B.A.lo k)
    (c : Copies H L) (pack : Spatial.Packing ℝ (2+1) n)
    (many : Fintype.card Bool * m < b)
    (test : Limit univ (contract p.group (occurrences S.M)) m C) :
    Cheap H (L*C*(2*(Fintype.card Bool)^b)*(2*(n*2))) := by
  apply B.outer_graph o w large pack many
  intro F s h
  apply projected (fewer c s)
  convert test _ (subset_univ _) h using 1
  congr 1
  exact Subsingleton.elim _ _

end Plan.Trial

end
end Voronoi.Banded
