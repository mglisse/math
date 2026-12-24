import Voronoi.Subsets.Counts

/-!
# Restricting exact winners to a set of labels
-/

namespace Voronoi.Subsets

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β : Type} [Fintype α] [LinearOrder α]
variable {S : Sample R3 χ} {i j T U : Finset S.label} {x y : S.label}
variable {W : Finset (Finset S.label)} {F : Finset (Fin (S.k+2))}
variable {k n b D C K L : ℕ} {u v : ℕ → ℕ} {c : β}
variable {X Y Z : R3} {d h r : ℝ}

variable {A : α → Site R3} {P : Test β} {q : α → Prop} [DecidablePred q]
variable {J M : Finset α} {G : Finset (Finset α)}

/-- The extra condition continues to hold after restricting the ambient labels. -/
def Stable (P : Test β) :=
  ∀ {α : Type} {q : α → Prop} [DecidablePred q] {A : α → Site R3}
    {J : Finset α} {c : β} {X : R3}, (∀ x ∈ J, q x) → P c A J X →
      P c (fun x : Subtype q => A x.val) (J.subtype q) X

omit [Fintype α]
section
omit [LinearOrder α]

theorem skew (q : α → Prop) (h : Skew A) : Skew (fun x : Subtype q => A x.val) :=
  ⟨fun _ _ n => h.disjoint _ _ (fun e => n (Subtype.ext e)),
    fun _ _ n => h.angle _ _ (fun e => n (Subtype.ext e))⟩

theorem restrict_exact (v : Exact A M X) (s : J ⊆ M) (ne : J.Nonempty)
    (b : ∀ x ∈ J, q x) (t : ∀ x ∈ M, q x → x ∈ J) :
    Exact (fun x : Subtype q => A x.val) (J.subtype q) X := by
  intro x
  rw [mem_subtype]
  refine ⟨fun p y => v.win (s p) _,?_⟩
  intro h
  obtain ⟨y,my⟩ := ne
  exact t _ ((v x.val).mpr fun z => (v.win (s my) z).trans (h ⟨y,b _ my⟩)) x.property

end

theorem card_restrict (b : ∀ J ∈ G, ∀ x ∈ J, q x) :
    (G.image (Finset.subtype q)).card = G.card := by
  apply card_image_iff.mpr
  intro i hi j hj e
  exact (subtype_map_of_mem (b i hi)).symm.trans
    ((congrArg (Finset.map (Function.Embedding.subtype q)) e).trans (subtype_map_of_mem (b j hj)))


theorem cost_restrict (G : Finset (Finset α)) (q : α → Prop) [DecidablePred q] :
    (support (G.image (Finset.subtype q))).card ≤ (support G).card := by
  let f (e : Subtype q × Subtype q) := (e.1.val,e.2.val)
  refine card_le_card_of_injOn f ?_ ?_
  · intro e m
    obtain ⟨T,mt,z⟩ := mem_biUnion.mp m
    obtain ⟨J,g,rfl⟩ := mem_image.mp mt
    obtain ⟨l,r,h⟩ := mem_two.mp z
    exact mem_biUnion.mpr ⟨J,g,mem_two.mpr ⟨mem_subtype.mp l,mem_subtype.mp r,h⟩⟩
  intro e _ d _ h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

end
end Voronoi.Subsets
