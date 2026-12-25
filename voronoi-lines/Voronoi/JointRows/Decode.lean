import Voronoi.JointRows.Graph

/-!
# Names on the lifted graph and multiplicity at a vertex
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

def base (e : Z → Name γ ι) (p : Pair Z) := labels (label e p.1,label e p.2)

theorem base_edge (c : CopiesAt e V L) (z : Z) :
    base e (edge V univ z) = labels (e z) :=
  congrArg Endpoint.labels (GraphCopies.labels (bounded c) (mem_univ z))

theorem repetitions (c : CopiesAt e V L) (g : f.Matching U v name)
    (sub : ∀ z, labels (e z) ∈ U) (a : Bool) (y : Bool × Z) (r : β) :
    ((graph V univ).filter fun t => side a t = y ∧ name (base e t) = r).card ≤ L := by
  let S := univ.filter fun z => V a z = V a y.2 ∧ name (labels (e z)) = r
  have t : S.card ≤ L := by
    refine (from_tags c).one a (j:=V a y.2) (subset_univ _)
      (fun z hz => (mem_filter.mp hz).2.1) ?_
    intro z hz w hw
    obtain ⟨_,i,j⟩ := mem_filter.mp hz
    obtain ⟨_,k,l⟩ := mem_filter.mp hw
    exact g.fixed a _ (sub z) _ (sub w)
      ((from_tags c).fixed a (mem_univ z) (mem_univ w) (i.trans k.symm)) (j.trans l.symm)
  refine (card_le_card ?_).trans (card_image_le.trans t : (S.image (edge V univ)).card ≤ L)
  intro x hx
  obtain ⟨m,eq,h⟩ := mem_filter.mp hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp m
  rw [base_edge c] at h
  rw [vertex_side] at eq
  refine mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,?_,h⟩)
  rw [← eq]
  exact (vertex_mem V a (mem_univ _)).2.symm

end
end Voronoi.JointRows
