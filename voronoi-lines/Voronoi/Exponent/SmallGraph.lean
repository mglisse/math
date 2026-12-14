import Voronoi.Exponent.TestGraph

/-!
# A test graph from a short list of pairs
-/

namespace Voronoi.Exponent.Nearest

open Finset Count
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q : ℕ} {S : Sample E χ} {F : S.label → S.label → Prop}
variable {r s : Fin (S.k+2)}

def TestGraph.Has (G : TestGraph S q) (x y : S.label) := ∃ e, G.x e = x ∧ G.y e = y

theorem TestGraph.make (roles : RoleGraph S F r s) (V : Finset (S.label × S.label))
    (ne : V.Nonempty) (small : V.card ≤ 9*q+6) (test : ∀ e ∈ V, F e.1 e.2) :
    ∃ G : TestGraph S q, (∀ e, F (G.x e) (G.y e)) ∧ ∀ z ∈ V, G.Has z.1 z.2 := by
  have e (z : V) : F z.val.1 z.val.2 := test _ z.property
  let I := V.image Prod.fst
  let J := V.image Prod.snd
  let l := fun z : V => (⟨z.val.1,mem_image_of_mem _ z.property⟩ : I)
  let m := fun z : V => (⟨z.val.2,mem_image_of_mem _ z.property⟩ : J)
  have ul : Function.Surjective l := by
    rintro ⟨i,hi⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact ⟨⟨z,hz⟩,rfl⟩
  have ur : Function.Surjective m := by
    rintro ⟨j,hj⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact ⟨⟨z,hz⟩,rfl⟩
  have ci : ∀ i : I, S.color i.val = r := by
    intro i
    obtain ⟨z,rfl⟩ := ul i
    exact (roles.color (e z)).1
  have cj : ∀ j : J, S.color j.val = s := by
    intro j
    obtain ⟨z,rfl⟩ := ur j
    exact (roles.color (e z)).2
  haveI : Nonempty V := ne.to_subtype
  let W : TestGraph S q := {
    I := I, J := J, edge := V
    i := Function.Embedding.subtype _, j := Function.Embedding.subtype _
    l := l, m := m, usedL := ul, usedR := ur
    simple := fun _ _ a b => Subtype.ext (Prod.ext (congrArg Subtype.val a)
      (congrArg Subtype.val b))
    capL := (Fintype.card_coe I).le.trans (card_image_le.trans small)
    capR := (Fintype.card_coe J).le.trans (card_image_le.trans small)
    roles := fun a b v => roles.diff ((ci a).symm.trans (v.trans (cj b)))
    left := fun a b => (ci a).trans (ci b).symm
    right := fun a b => (cj a).trans (cj b).symm }
  exact ⟨W,e,fun a h => ⟨⟨a,h⟩,rfl,rfl⟩⟩

end Voronoi.Exponent.Nearest
