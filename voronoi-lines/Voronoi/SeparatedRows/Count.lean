import Voronoi.SeparatedRows.Samples

/-!
# A single exponential per pair for separated triples and quartets
-/

namespace Voronoi.SeparatedRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {d : ℕ} {τ : ℝ}

open Towers

def Eligible {α : Type} (L : α → Site R3) (τ : ℝ) (k : ℕ) (I : Finset α) :=
  I.card = k+2 ∧ ∃ X, Exact L I X ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    ∀ a ∈ I, ∀ b ∈ I, τ*dist ((L a).foot X) ((L b).foot X) ≤ dist ((L x).foot X) ((L y).foot X)

/-- At each chosen ball, all contact distances are at least a
fixed fraction of its contact diameter. There is no condition on
its radius, transverse width, or angles between winning lines. -/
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
  let Q := fun (i : Finset α) X d => ∀ x ∈ i, ∀ y ∈ i, x ≠ y →
    τ*d ≤ dist ((L x).foot X) ((L y).foot X)
  have choose (i) (m : i ∈ A) :
      i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,v⟩ := h _ m
    have e : Leads none L i X := u
    obtain ⟨r,z,w⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    obtain ⟨x,hx,y,hy,d⟩ := w.attained
    refine ⟨l,X,r,z,w,?_⟩
    rw [← d]
    exact fun a s b t k => v a s b t k x hx y hy
  obtain ⟨U,sub,many,s,w⟩ := Short.color_marks sk cap choose
  exact ⟨U,sub,many,s,fun _ _ _ v => w _ v.mem _ v.left _ v.right v.ne⟩

end
end Voronoi.SeparatedRows
