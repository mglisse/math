import Voronoi.JointRows.Decode
import Voronoi.JointRows.Probes

/-!
# Applying the graph hypothesis to indexed edges
-/

namespace Voronoi.JointRows

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space Joint Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

open LocalGrid GraphCopies StarTriples
variable {Z δ : Type} [Fintype Z] {V : Bool → Z → δ} {e : Z → Name γ ι}
variable {f : Family u α β} {d : α → Bool} {v : γ → α} {name : γ × γ → β}
variable {U : Finset (γ × γ)} {A : γ × γ → Finset ι} {p : γ → ι → ℝ}

variable [LinearOrder ι]

variable [Fintype ι] [Nonempty ι]

theorem pay (c : CopiesAt e V L) (g : f.Matching U v name) (t : Test f b L C)
    (sub : ∀ z, labels (e z) ∈ U) (x : Fin b → Z → ι)
    (used : ∀ k z, f.row (x k z) = name (labels (e z)))
    (ord : ∀ k l, k < l → ∀ z y a, V a z = V a y → u (x k z) < u (x l y))
    (near : ∀ k z a, lengthAt (f.coord d ∘ v) (e z) (x k z) a ≤ 10 * step ι (u (x k z))) :
    Fintype.card Z ≤ C * ((univ.image (V false)).card + (univ.image (V true)).card) := by
  letI : Inhabited ι := Classical.inhabited_of_nonempty inferInstance
  have read (k z) : assign V univ (x k) (edge V univ z) = x k z :=
    GraphCopies.read _ (bounded c) (simple c) (mem_univ z)
  rw [← card_univ]
  apply GraphCopies.transfer (bounded c) (simple c)
  apply thin
  apply t _ (name ∘ base e) (v ∘ Prod.fst ∘ label e) (ref ∘ label e)
    (fun k => assign V univ (x k))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y hy a
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    simp only [Function.comp_apply,base_edge c,tag c]
    have r := g.ports _ (sub z) a
    cases a <;> exact r
  · intro a y r
    convert repetitions c g sub a y r using 4
  · intro k y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    rw [read,Function.comp_apply,base_edge c,used]
  · intro k l lt y hy w hw a eq
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    rw [read,read]
    exact ord _ _ lt _ _ _ (shared eq)
  · intro k y hy a
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    simp only [Function.comp_apply,tag c,read]
    have q := near k z a
    have l : side a (labels (e z)) = (side a (e z)).1 := by cases a <;> rfl
    unfold lengthAt at q
    rw [l] at q
    exact (f.tree _).future _ le_rfl q

end
end Voronoi.JointRows
