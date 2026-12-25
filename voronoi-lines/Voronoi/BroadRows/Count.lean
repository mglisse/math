import Voronoi.BroadRows.Samples

/-!
# Counting exact triples and quartets with a distant contact
-/

namespace Voronoi.BroadRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth Bundle
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {a A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}
variable {χ : Option ℕ}

open Towers

/-- Each chosen ball contains a contact separated from some winning
line by a fixed fraction of the contact diameter. -/
theorem per_pair (pt : 0 < τ) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ M : Finset (Finset α), (∀ i ∈ M, Eligible L τ k i) →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨C,c⟩ := DiameterBand.count (samples none pt)
  refine ⟨C,?_⟩
  intro n α _ _ a l L sk k pk cap A h
  apply c n a l L sk k pk cap A
  let Q := BroadAt L τ
  have choose (i) (m : i ∈ A) :
      i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,a,m,b,t,v⟩ := h _ m
    have e : Leads none L i X := u
    obtain ⟨r,z,w⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    obtain ⟨x,hx,y,hy,d⟩ := w.attained
    refine ⟨l,X,r,z,w,a,m,b,t,?_⟩
    rw [← d]
    exact v x hx y hy
  obtain ⟨U,sub,many,s,w⟩ := Short.color_marks sk cap choose
  exact ⟨U,sub,many,s,w⟩

end
end Voronoi.BroadRows
