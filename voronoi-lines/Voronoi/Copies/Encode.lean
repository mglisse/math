import Voronoi.Copies.Names
import Voronoi.Exponent.Samples

/-!
# A pair determines its copies
-/

namespace Voronoi.Copies

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {F G : α → α → Prop} {M N : Finset (Finset α)} {p : β → α} {v : α → α → β}
variable {a b k n q m D L : ℕ}

/-- The extra information at a vertex is the same when read off any
of its incident edges in the mark. -/
def Consistent (M : Finset (Finset α)) (tag : Finset α → α → γ) :=
  ∀ i ∈ M, ∀ j ∈ M, ∀ x ∈ i, ∀ y ∈ i, x ≠ y → x ∈ j → y ∈ j → tag i x = tag j x

omit [Fintype α] in
/-- At most one extra index in the original label type is needed.
Reading the copy at x is permitted to use x and its index but not y. -/
theorem encode [Nonempty α] {tag : Finset α → α → γ} (t : Consistent M tag) :
    ∃ (p : α ×ₗ α → α) (v : α → α → α ×ₗ α) (f : Finset α → Finset (α ×ₗ α))
        (read : α ×ₗ α → γ), Names M p v f ∧ (∀ x y, p (v x y) = x) ∧
        ∀ i ∈ M, ∀ x ∈ i, ∀ y ∈ i, x ≠ y → read (v x y) = tag i x := by
  let rel := fun x y i => i ∈ M ∧ x ∈ i ∧ y ∈ i ∧ x ≠ y
  let rep := fun x y => Classical.epsilon (rel x y)
  let raw := fun x y => tag (rep x y) x
  have one {i x y} (m : i ∈ M) (l : x ∈ i) (r : y ∈ i) (d : x ≠ y) : raw x y = tag i x := by
    have e : rel x y (rep x y) := Classical.epsilon_spec (show ∃ i, rel x y i from ⟨i,m,l,r,d⟩)
    exact t _ e.1 i m x e.2.1 y e.2.2.1 d l r
  let name := fun x a => toLex (x,Function.invFun (raw x) a)
  let w := fun i x => name x (tag i x)
  let v := fun x y => name x (raw x y)
  let p := fun x : α ×ₗ α => (ofLex x).1
  let read := fun x : α ×ₗ α => raw (p x) (ofLex x).2
  refine ⟨p,v,fun i => i.image (w i),read,⟨?_,?_,?_⟩,fun _ _ => rfl,?_⟩
  · intro i _
    rw [image_image,show p ∘ w i = id from rfl,image_id]
  · intro i _
    exact card_image_of_injOn fun _ _ _ _ h => congrArg p h
  · rintro i m ⟨x₀,y₀⟩ b
    obtain ⟨l,r,lt⟩ := mem_two.mp b
    obtain ⟨x,hx,a⟩ := mem_image.mp l
    obtain ⟨y,hy,c⟩ := mem_image.mp r
    dsimp only at a c lt
    rw [← a,← c]
    rw [← a,← c] at lt
    have ne : x ≠ y := by rintro rfl; exact lt_irrefl _ lt
    have xy : x < y := (Prod.Lex.lt_iff.mp lt).resolve_right (fun k => ne k.1)
    exact ⟨mem_two.mpr ⟨hx,hy,xy⟩,congrArg (name x) (one m hx hy ne),
      congrArg (name y) (one m hy hx ne.symm)⟩
  intro i m x l y r d
  exact (Function.invFun_eq (f:=raw x) ⟨y,rfl⟩).trans (one m l r d)

end
end Voronoi.Copies
