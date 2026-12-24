import Voronoi.Axial.Path

/-!
# A direct edge count using one reference per right endpoint
-/

namespace Voronoi.Axial

open Finset Exponent AngularCount Reach
open scoped Classical
noncomputable section

variable {ι : Type} {m n h : ℕ} {a b c d : ι}
variable {V : Finset ι} {E : Finset (ι × ι)}
variable {X : Fin m → ι → ℝ}

def halves (n : ℕ) := 2*n+1

theorem ordered_count (A : AffineOrder X) (B : Blocked E X n) (big : halves (halves n) ≤ m)
    (ends : E ⊆ V ×ˢ V)
    (ordered : ∀ ⦃x y⦄, (x,y) ∈ E → ∀ i, X i x ≤ X i y) : E.card ≤ 3 * V.card := by
  let z := X (middle big)
  have pick (y : ι) : ∃ a : ι, ∀ x : ι, (x,y) ∈ E → (a,y) ∈ E ∧ z a ≤ z x := by
    by_cases g : ∃ x, (x,y) ∈ E
    · obtain ⟨x,e⟩ := g
      obtain ⟨a,u,v⟩ := exists_min_image (V.filter (fun x => (x,y) ∈ E)) z
        ⟨x,mem_filter.mpr ⟨(mem_product.mp (ends e)).1,e⟩⟩
      exact ⟨a,fun x f => ⟨(mem_filter.mp u).2,v x (mem_filter.mpr
        ⟨(mem_product.mp (ends f)).1,f⟩)⟩⟩
    · exact ⟨y,fun x e => (g ⟨x,e⟩).elim⟩
  choose D ref using pick
  let R := E.filter (fun e => D e.2 = e.1)
  have cr : R.card ≤ V.card := by
    refine card_le_card_of_injOn Prod.snd
      (fun e h => (mem_product.mp (ends (mem_filter.mp h).1)).2) ?_
    rintro ⟨a,b⟩ x ⟨c,d⟩ y eq
    change b = d at eq
    subst d
    exact Prod.ext ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2) rfl
  let U (s : Bool) := E.filter (fun e =>
    Prior (X ∘ half big s) (fun u v => (u,v) ∈ E) e.1 e.2)
  have cu (s : Bool) : (U s).card ≤ V.card := by
    refine card_le_card_of_injOn Prod.fst
      (fun e h => (mem_product.mp (ends (mem_filter.mp h).1)).1) ?_
    rintro ⟨c,b⟩ x ⟨a,d⟩ y eq
    change c = a at eq
    subst a
    obtain ⟨u,v⟩ := mem_filter.mp x
    obtain ⟨w,z⟩ := mem_filter.mp y
    exact Prod.ext rfl (one_right A B (h:=halves n) le_rfl ordered (half big s) u w v z)
  have cov : E ⊆ R ∪ (U false ∪ U true) := by
    rintro ⟨x,y⟩ e
    by_cases h : D y = x
    · exact mem_union_left _ (mem_filter.mpr ⟨e,h⟩)
    obtain ⟨s,w⟩ := persists A big (ref y x e).2
    have d : (x,y) ∈ U s := mem_filter.mpr ⟨e,D y,(ref y x e).1,h,w⟩
    apply mem_union_right
    cases s
    · exact mem_union_left _ d
    · exact mem_union_right _ d
  apply (card_le_card cov).trans
  have a := (card_union_le R _).trans (Nat.add_le_add cr
    ((card_union_le _ _).trans (Nat.add_le_add (cu false) (cu true))))
  exact a.trans (by omega)

end
end Voronoi.Axial
