import Voronoi.Exponent.Orders
import Voronoi.Exponent.ParabolicBlocks
import Voronoi.Exponent.InsertLeaf
import Voronoi.Exponent.Links

/-!
# Small graphs on two roles

Use just the labels actually tested, so every label has a witness
in every step. A winning pair is a strict winner on these labels.
A degree-one vertex of every such graph suffices for the sparse cover.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q : ℕ} {S : Sample E χ} {F : S.label → S.label → Prop}

structure TestGraph (S : Sample E χ) (q : ℕ) where
  I : Type
  J : Type
  edge : Type
  [fi : Fintype I]
  [fj : Fintype J]
  [fe : Fintype edge]
  [ne : Nonempty edge]
  i : I ↪ S.label
  j : J ↪ S.label
  l : edge → I
  m : edge → J
  usedL : Function.Surjective l
  usedR : Function.Surjective m
  simple : ∀ a b, l a = l b → m a = m b → a = b
  capL : Fintype.card I ≤ 9*q+6
  capR : Fintype.card J ≤ 9*q+6
  roles : ∀ x y, S.color (i x) ≠ S.color (j y)
  left : ∀ x y, S.color (i x) = S.color (i y)
  right : ∀ x y, S.color (j x) = S.color (j y)

attribute [instance] TestGraph.fi TestGraph.fj TestGraph.fe TestGraph.ne

namespace TestGraph

variable (G : TestGraph S q)

abbrev x (e : G.edge) := G.i (G.l e)
abbrev y (e : G.edge) := G.j (G.m e)
abbrev A (i : G.I) := S.L (G.i i)
abbrev B (j : G.J) := S.L (G.j j)
abbrev edges := (univ : Finset G.edge)

def Leaf : Prop :=
  ∃ z ∈ G.edges, (∀ a ∈ G.edges, G.l a = G.l z → a = z) ∨
    (∀ a ∈ G.edges, G.m a = G.m z → a = z)

theorem usedLeft (i : G.I) : ∃ e ∈ G.edges, G.l e = i := by
  obtain ⟨e,rfl⟩ := G.usedL i
  exact ⟨e,mem_univ _,rfl⟩

theorem usedRight (j : G.J) : ∃ e ∈ G.edges, G.m e = j := by
  obtain ⟨e,rfl⟩ := G.usedR j
  exact ⟨e,mem_univ _,rfl⟩

theorem pair : ∀ a ∈ G.edges, ∀ b ∈ G.edges, G.l a = G.l b → G.m a = G.m b → a = b :=
  fun a _ b _ => G.simple a b

theorem exists_edge : G.edges.Nonempty := univ_nonempty

theorem distinct (i : G.I) (j : G.J) : G.i i ≠ G.j j :=
  fun e => G.roles i j (congrArg S.color e)

theorem left_feet {S : Sample E} (G : TestGraph S q) (a b : G.I) (h : a ≠ b) (X : E) : (G.A a).foot X ≠ (G.A b).foot X :=
  S.skew.feet (G.i.injective.ne h) X

theorem right_feet {S : Sample E} (G : TestGraph S q) (a b : G.J) (h : a ≠ b) (X : E) : (G.B a).foot X ≠ (G.B b).foot X :=
  S.skew.feet (G.j.injective.ne h) X

theorem wins {S : Sample E} (G : TestGraph S q) {e : G.edge} {r : Finset S.label} (h : S.Hit r (G.x e) (G.y e)) :
    Mixed.Win G.A G.B (G.l e) (G.m e) (S.X r) :=
  ⟨h.tie,fun _ n => h.strict (.inl (G.left _ _)) (G.i.injective.ne n.symm) (G.distinct _ _),
    fun _ n => h.symm.strict (.inl (G.right _ _)) (G.j.injective.ne n.symm) (G.distinct _ _).symm⟩

theorem few : Fintype.card G.edge ≤ (9*q+6)^2 := by
  have b := Fintype.card_le_of_injective (fun e => (G.l e,G.m e))
    (fun a d t => G.simple a d (congrArg Prod.fst t) (congrArg Prod.snd t))
  rw [Fintype.card_prod] at b
  rw [sq]
  exact b.trans (Nat.mul_le_mul G.capL G.capR)

def Ordered : Prop := ∃ p : G.I ⊕ G.J → ℝ,
  Function.Injective p ∧ NoAlternation (Local.Link G.edges G.l G.m) univ p

def Outcome : Prop := G.Ordered ∨ G.Leaf

def label : G.I ⊕ G.J → S.label := Sum.elim G.i G.j

theorem label_inj : Function.Injective G.label := by
  rintro (a|a) (b|b) e
  · exact congrArg Sum.inl (G.i.injective e)
  · exact (G.distinct _ _ e).elim
  · exact (G.distinct _ _ e.symm).elim
  · exact congrArg Sum.inr (G.j.injective e)

theorem ordered {U : Finset S.label} (core : Layers.Core (either F) U 1) (h : G.Ordered)
    (all : ∀ i ∈ U, ∀ j ∈ U, F i j → ∃ e, G.x e = i ∧ G.y e = j) :
    Layers.Orderable (either F) U := by
  obtain ⟨p,inj,t⟩ := h
  obtain ⟨z,_⟩ := G.exists_edge
  haveI : Nonempty (G.I ⊕ G.J) := ⟨.inl (G.l z)⟩
  let f := Function.invFun G.label
  have l : Function.LeftInverse f G.label := Function.leftInverse_invFun G.label_inj
  have edges (x) (hx : x ∈ U) (y) (hy : y ∈ U) (g : either F x y) :
      Local.Link G.edges G.l G.m (f x) (f y) ∧ G.label (f x) = x := by
    rcases g with h|h
    · obtain ⟨e,rfl,rfl⟩ := all _ hx _ hy h
      have a : f (G.x e) = .inl (G.l e) := l (.inl (G.l e))
      have b : f (G.y e) = .inr (G.m e) := l (.inr (G.m e))
      exact ⟨⟨_,mem_univ e,.inl ⟨a,b⟩⟩,by rw [a]; rfl⟩
    · obtain ⟨e,rfl,rfl⟩ := all _ hy _ hx h
      have a : f (G.x e) = .inl (G.l e) := l (.inl (G.l e))
      have b : f (G.y e) = .inr (G.m e) := l (.inr (G.m e))
      exact ⟨⟨_,mem_univ e,.inr ⟨b,a⟩⟩,by rw [b]; rfl⟩
  have ok (x) (hx : x ∈ U) : G.label (f x) = x := by
    obtain ⟨y,hy,g,_⟩ := core.fresh_neighbor hx x
    exact (edges _ hx _ hy g).2
  refine ⟨p ∘ f,?_,?_⟩
  · intro x hx y hy eq
    exact (ok x hx).symm.trans ((congrArg G.label (inj eq)).trans (ok y hy))
  · intro a ha b hb c hc d hd e g
    exact t _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
      (edges _ ha _ hb e).1 (edges _ hc _ hd g).1

theorem sparse {c d : Fin (S.k+2)} (diff : c ≠ d)
    (roles : ∀ ⦃x y⦄, F x y → S.color x = c ∧ S.color y = d)
    (test : ∀ W : TestGraph S q, (∀ e, F (W.x e) (W.y e)) → W.Outcome) :
    Sparse univ F q 1 := by
  have r : RoleGraph S F c d := ⟨diff,roles⟩
  let left := fun x => S.color x = c
  refine Sparse.of_graph _ r.simple (Layers.core_ordered_exclusion r.simple ?_)
    (fun _ _ g => .inl g)
  intro U _ small core
  have ne := core.has_pair r.simple r.sides
  let V := Layers.pairs (either F) left U
  have e (z : V) : F z.val.1 z.val.2 := by
    obtain ⟨_,g,a⟩ := Layers.mem_pairs.mp z.property
    exact r.direct g a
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
  have si : I ⊆ U := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (Layers.mem_pairs.mp hz).1.1
  have sj : J ⊆ U := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact (Layers.mem_pairs.mp hz).1.2
  have ci : ∀ i : I, S.color i.val = c := by
    intro i
    obtain ⟨z,rfl⟩ := ul i
    exact (roles (e z)).1
  have cj : ∀ j : J, S.color j.val = d := by
    intro j
    obtain ⟨z,rfl⟩ := ur j
    exact (roles (e z)).2
  haveI : Nonempty V := ne.to_subtype
  let W : TestGraph S q := {
    I := I, J := J, edge := V
    i := Function.Embedding.subtype _, j := Function.Embedding.subtype _
    l := l, m := m, usedL := ul, usedR := ur
    simple := fun _ _ a b => Subtype.ext (Prod.ext (congrArg Subtype.val a)
      (congrArg Subtype.val b))
    capL := (Fintype.card_coe I).le.trans ((card_le_card si).trans small)
    capR := (Fintype.card_coe J).le.trans ((card_le_card sj).trans small)
    roles := fun a b v => diff ((ci a).symm.trans (v.trans (cj b)))
    left := fun a b => (ci a).trans (ci b).symm
    right := fun a b => (cj a).trans (cj b).symm }
  rcases test W e with h|⟨z,_,p⟩
  · apply W.ordered core h
    intro x hx y hy g
    have mem : (x,y) ∈ V := Layers.mem_pairs.mpr ⟨⟨hx,hy⟩,.inl g,(roles g).1⟩
    exact ⟨⟨(x,y),mem⟩,rfl,rfl⟩
  apply False.elim
  apply core.no_leaf r.simple r.sides
  refine ⟨z.val,z.property,?_⟩
  rcases p with h|h
  · exact .inl fun a ha t => congrArg Subtype.val (h ⟨a,ha⟩ (mem_univ _) (Subtype.ext t))
  · exact .inr fun a ha t => congrArg Subtype.val (h ⟨a,ha⟩ (mem_univ _) (Subtype.ext t))

end TestGraph
end Voronoi.Exponent.Nearest
