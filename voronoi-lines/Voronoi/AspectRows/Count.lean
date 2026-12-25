import Voronoi.AspectRows.Samples

/-!
# Uniform count of exact triples and quartets in one aspect band
-/

namespace Voronoi.AspectRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth Aspect
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {a A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}
variable {χ : Option ℕ}

open Towers

/-- The factor per pair is independent of the positive parameter a,
even if it tends to zero with the number of lines. -/
theorem per_pair (pt : 0 < τ) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ a : ℝ, 0 < a → ∀ M : Finset (Finset α), (∀ i ∈ M, Aspect.Eligible L τ a k i) →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨C,c⟩ := DiameterBand.count (samples none pt)
  refine ⟨C,?_⟩
  intro n α _ _ s l L sk k pk cap a pa A h
  apply c n s l L sk k pk cap A
  let Q := BandAt L τ a
  have choose (i) (m : i ∈ A) :
      i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,v⟩ := h _ m
    have e : Leads none L i X := u
    obtain ⟨r,z,w⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    refine ⟨l,X,r,z,w,?_⟩
    rwa [diameter w] at v
  obtain ⟨U,sub,many,s,w⟩ := Short.color_marks sk cap choose
  exact ⟨U,sub,many,s,a,pa,w⟩

end
end Voronoi.AspectRows
