import Voronoi.Subsets.Restriction

/-!
# Restricting observations and tests to a set of colors

The old colors are retained on the labels used. Renumbering them
injectively means that a test on two new colors is also a test on
the same two old colors, with the original exceptional set.
-/

namespace Voronoi.Subsets

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α β : Type} {k d m n : ℕ} {L : α → Site R3} {G : Finset (Finset α)}
variable {X : Finset α → R3} {c : α → Fin (k+2)} {F : Finset (Fin (k+2))}

theorem to_colored (checks : Recorded d L G X c)
    (win : ∀ i ∈ G, Weak L i (X i)) (inj : ∀ i ∈ G, Set.InjOn c (i : Set α))
    (size : ∀ i ∈ G, i.card = k+2) :
    ∃ r : Colored L G k (some d), r.center = X := by
  have one (i : Finset α) : ∃ r a, i ∈ G → Mark L i (X i) r a (some d) := by
    by_cases h : i ∈ G
    · obtain ⟨r,a,t⟩ := Leads.mark (χ:=some d) (win i h) (checks.separate i h)
        (by rw [size _ h]; omega)
      exact ⟨r,a,fun _ => t⟩
    exact ⟨0,0,fun l => (h l).elim⟩
  choose r a t using one
  exact ⟨⟨X,r,a,c,size,t,inj,checks⟩,rfl⟩

theorem restrict_colors [LinearOrder α] (checks : Recorded d L G X c)
    (win : ∀ i ∈ G, Weak L i (X i)) (inj : ∀ i ∈ G, Set.InjOn c (i : Set α))
    (keep : ∀ i ∈ G, i.image c = F) (size : F.card = m+2) :
    let q := fun x => c x ∈ F
    ∃ r : Colored (fun x : Subtype q => L x.val) (G.image (Finset.subtype q)) m (some d),
      ∀ i ∈ G, r.center (i.subtype q) = X i := by
  let q := fun x => c x ∈ F
  let e := Function.Embedding.subtype q
  let f := Fintype.equivFinOfCardEq (α:=↥F) (n:=m+2) (by simpa using size)
  let a (x : Subtype q) := f ⟨c x.val,x.property⟩
  have back (x y : Subtype q) (b : a x = a y) : c x.val = c y.val :=
    congrArg Subtype.val (f.injective b)
  have he (i) (h : i ∈ G) : (i.subtype q).map e = i :=
    subtype_map_of_mem fun x l => show c x ∈ F by rw [← keep i h]; exact mem_image_of_mem _ l
  let B := fun x : Subtype q => L x.val
  let H := G.image (Finset.subtype q)
  let Y := fun j : Finset (Subtype q) => X (j.map e)
  have t : Recorded d B H Y a := by
    constructor
    · intro i h x l y r z
      obtain ⟨i,u,rfl⟩ := mem_image.mp h
      unfold Y
      rw [he i u]
      exact checks.separate _ u _ (mem_subtype.mp l) _ (mem_subtype.mp r)
        (fun w => z (Subtype.ext w))
    · intro i h j u b x l y r z p s
      obtain ⟨i,w,rfl⟩ := mem_image.mp h
      obtain ⟨j,v,rfl⟩ := mem_image.mp u
      unfold Y at b
      rw [he i w,he j v] at b
      exact congrArg (Finset.subtype q) (checks.once _ w _ v b _ (mem_subtype.mp l)
        _ (mem_subtype.mp r) (fun b => z (Subtype.ext b)) (mem_subtype.mp p) (mem_subtype.mp s))
    intro V
    obtain ⟨Z,h,p⟩ := checks.tests (V.map e)
    rw [card_map] at h
    refine ⟨Z,h,?_⟩
    intro i m out x l y r z u v roles
    obtain ⟨i,j,rfl⟩ := mem_image.mp m
    unfold Y at out ⊢
    rw [he i j] at out ⊢
    have role : ∀ w ∈ V.map e, c w = c x.val ∨ c w = c y.val := by
      intro w s
      obtain ⟨l,g,rfl⟩ := mem_map.mp s
      exact (roles l g).imp (back _ _) (back _ _)
    obtain ⟨v,h,g⟩ := p _ j out _ (mem_subtype.mp l) _ (mem_subtype.mp r)
      (fun a => z (Subtype.ext a)) (mem_map_of_mem e u) (mem_map_of_mem e v) role
    exact ⟨v,h,fun w a b t => g _ (mem_map_of_mem e a)
      (fun d => b (Subtype.ext d)) (fun d => t (Subtype.ext d))⟩
  have valid : ∀ i ∈ H, Weak B i (Y i) := by
    intro j h x l y
    obtain ⟨i,g,rfl⟩ := mem_image.mp h
    unfold Y
    rw [he i g]
    exact win i g _ (mem_subtype.mp l) y.val
  have unique : ∀ i ∈ H, Set.InjOn a (i : Set (Subtype q)) := by
    intro j h x l y r z
    obtain ⟨i,g,rfl⟩ := mem_image.mp h
    exact Subtype.ext (inj i g (mem_subtype.mp l) (mem_subtype.mp r) (back x y z))
  have card : ∀ i ∈ H, i.card = m+2 := by
    intro j h
    obtain ⟨i,g,rfl⟩ := mem_image.mp h
    rw [← card_map (f:=e),he i g,← card_image_of_injOn (inj i g),keep i g,size]
  obtain ⟨r,h⟩ := to_colored t valid unique card
  exact ⟨r,fun i l => by rw [h]; exact congrArg X (he i l)⟩

end
end Voronoi.Subsets
