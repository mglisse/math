import Voronoi.Synchrony.Angular
import Voronoi.LocalFrames.Read

/-!
# Changing the orientation of a graph of local angular observations
-/

namespace Voronoi.WalkSteps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {c ε η J s : ℝ} {w : Finset S.label → ℝ}
variable {F G : S.label → S.label → Prop} {n m k l : ℕ}
variable {i j : Fin n} {U W E : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {d₀ : LocalSteps S c ε η J s w F n}

theorem reorient (d : LocalSteps S c ε η J s w F n)
    (sub : ∀ ⦃x y⦄, G x y → either F x y) :
    Nonempty (LocalSteps S c ε η J s w G n) := by
  have pick (e : Edges G) : ∃ f : Edges F, f.val = e.val ∨ f.val = e.val.swap := by
    rcases sub e.property with a|a
    · exact ⟨⟨e.val,a⟩,.inl rfl⟩
    exact ⟨⟨e.val.swap,a⟩,.inr rfl⟩
  choose edge p using pick
  have hit {x : S.label} {e : Edges G} (h : touches x e) : touches x (edge e) := by
    unfold touches at *
    rcases p e with q|q
    · rwa [q]
    rw [q]
    exact h.symm
  refine ⟨d.setup,d.dir,d.cap,d.size,fun i e => d.row i (edge e),
    fun i e => d.which i (edge e),d.V,d.unit,?_,
    fun _ _ lt _ _ _ a b => d.order lt (hit a) (hit b),fun _ _ lt e => d.same lt (edge e)⟩
  intro i e
  have h := d.pin i (edge e)
  rcases p e with q|q
  · rw [q] at h
    exact h
  rw [q] at h
  exact ⟨h.hit.symm,h.first.symm,h.near,fun _ u => h.off _ u.symm,h.small⟩

end
end Voronoi.WalkSteps
