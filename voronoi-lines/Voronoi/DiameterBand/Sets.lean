import Voronoi.DiameterBand.Count

/-!
# A single exponential per supporting pair for bounded diameter ratio
-/

namespace Voronoi.DiameterBand

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R K D H : ℝ}

/-- Different exact minimizing sets may use unrelated centers. Only
the ratio of the diameters of the contact sets is bounded. -/
theorem per_pair (K : ℝ) (p : 0 < K) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ D : ℝ, ∀ M : Finset (Finset α),
      (∀ i ∈ M, i.card = k+2 ∧ ∃ X, Exact A i X ∧
        Metric.diam ((fun j => (A j).foot X) '' (i : Set α)) ∈ Set.Icc D (K*D)) →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨C,c⟩ := count (wide none p)
  refine ⟨C,?_⟩
  intro n α _ _ a l A sk k pk cap D M t
  refine c n a l A sk k pk cap M ?_
  have h (i) (m : i ∈ M) : i.card = k+2 ∧ ∃ X r d, Mark A i X r d ∧ d ∈ Set.Icc D (K*D) := by
    obtain ⟨s,X,b,v⟩ := t i m
    obtain ⟨r,d,g⟩ := Leads.mark (χ:=none) b (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    rw [Aspect.diameter g] at v
    exact ⟨s,X,r,d,g,v⟩
  obtain ⟨U,sub,many,y,w⟩ := Short.color_marks (Q:=fun _ _ d => d ∈ Set.Icc D (K*D)) sk cap h
  exact ⟨U,sub,many,y,D,w⟩

end
end Voronoi.DiameterBand
