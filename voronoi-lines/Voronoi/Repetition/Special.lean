import Voronoi.Repetition.Pairs
import Voronoi.Width
import Voronoi.Transverse
import Voronoi.Nearby

/-!
# Consequences for diameter bands and transverse directions
-/

namespace Voronoi

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

namespace Width

/-- An arbitrary subset of exact triples or quartets. The two labels left
after k deletions are the pair used for the count. -/
theorem one_interval_loglog :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ (D : ℝ), 0 < D → ∀ A : Finset (Finset α), (∀ i ∈ A, InBand L k D i) →
      (A.card:ℝ) ≤ C * (support A).card * (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  obtain ⟨C,r,c,t⟩ := (band_count V P).support_loglog_zero
  refine ⟨C,r,c,?_⟩
  intro α _ _ n L sk k pk cap D pd A g
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap (Q:=fun _ _ d => d ∈ Set.Icc D (2*D)) g
  exact t n sk pk cap A ⟨U,sub,many,s,D,pd,w⟩

/-- Only pairs which occur together in the same interval are charged. -/
theorem intervals_loglog :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ B : Finset ℝ, (∀ D ∈ B, 0 < D) →
    ∀ A : Finset (Finset α), (∀ i ∈ A, ∃ D ∈ B, InBand L k D i) →
      (A.card:ℝ) ≤ C * (∑ D ∈ B, ((support (A.filter (InBand L k D))).card:ℝ)) *
        (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨C,r,p,bound⟩ := one_interval_loglog
  refine ⟨C,r,p,?_⟩
  intro α _ _ n L sk k pk cap B pB A m
  let f := fun D => A.filter (InBand L k D)
  have sub : A ⊆ B.biUnion f := by
    intro i hi
    obtain ⟨D,h,e⟩ := m i hi
    exact mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨hi,e⟩⟩
  have t := (card_le_card sub).trans card_biUnion_le
  have u : (A.card:ℝ) ≤ ∑ D ∈ B, ((f D).card:ℝ) := by exact_mod_cast t
  rw [mul_sum,sum_mul]
  exact u.trans (sum_le_sum fun D h =>
    bound n L sk k pk cap D (pB D h) (f D) (fun _ x => (mem_filter.mp x).2))

end Width

namespace Transverse

variable {τ : ℝ}

/-- The set of witnesses can be any subfamily of the qualifying exact
triples, or any subfamily of the qualifying exact quartets. Only one pair
of directions in each witness must have the stated gap. -/
theorem separated_pairs_loglog (pt : 0 < τ) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ A : Finset (Finset α),
      (∀ i ∈ A, i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧
        (∃ x ∈ i, ∃ y ∈ i, |inner ℝ (L x).u (L y).u| ≤ 1-τ) ∧
        ∀ x ∈ i, ∀ y ∈ i, x ≠ y → τ*d ≤ dist ((L x).foot X) ((L y).foot X)) →
      (A.card:ℝ) ≤ C * (support A).card * (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  obtain ⟨C,r,c,t⟩ := (count V P pt).support_loglog_zero
  refine ⟨C,r,c,?_⟩
  intro α _ _ n L sk k pk cap A g
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap (Q:=quality L τ) g
  exact t n sk pk cap A ⟨U,sub,many,s,w⟩

end Transverse

namespace Nearby

open Transverse

variable {τ : ℝ}

/-- No lower bound is required on the distances between contacts.
The transverse pair may change from mark to mark. -/
theorem one_pair_loglog (pt : 0 < τ) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ A : Finset (Finset α), Family L A k →
      (∀ i ∈ A, ∃ x ∈ i, ∃ y ∈ i, |inner ℝ (L x).u (L y).u| ≤ 1-τ) →
      (A.card:ℝ) ≤ C * (support A).card * (1+Real.log (Fintype.card α:ℝ)) *
        (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  obtain ⟨C,r,c,t⟩ := (count V P (by positivity : 0 < 4/τ)).support_loglog
  refine ⟨C,r,c,?_⟩
  intro α _ _ n L sk k pk cap A g h
  obtain ⟨U,sub,many,⟨s⟩⟩ := g.retain sk cap
  suffices w : retained (Turning (4/τ)) n sk pk cap A by
    simpa only [pow_one] using t n sk pk cap A w
  refine ⟨U,sub,many,s,?_⟩
  intro i hi
  obtain ⟨x,hx,y,hy,sep⟩ := h i (sub hi)
  exact ⟨x,hx,y,hy,across pt (L x).unit (L y).unit sep⟩

end Nearby

end
end Voronoi
