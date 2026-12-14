import Voronoi.Log.Heavy
import Voronoi.Timeline.Partition

/-!
# Ordering the points so that every net cell is consecutive
-/

namespace Voronoi.Orders.Space

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] [LinearOrder ι]
variable {S : Finset E} {T U : Finset ι} {V : ι → Finset E}
variable {f : NetTree S} {r : E → ℕ} {a b k n t u D : ℕ} {K R : ℝ}

open Voronoi.Timeline

/-- At scale n the equal ranks are exactly the cells of the net.
Every coarser cell already forms a block. -/
structure Compatible (f : NetTree S) (n : ℕ) (r : E → ℕ) : Prop where
  ties : ∀ x ∈ S, ∀ y ∈ S, r x = r y ↔ f.point n x = f.point n y
  between : ∀ t, n ≤ t → ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x ≤ r y → r y ≤ r z →
    f.point t x = f.point t z → f.point t x = f.point t y

theorem refine (h : Compatible f (n+1) r) : ∃ v, Compatible f n v := by
  let c (x : E) := if hx : x ∈ S then (S.equivFin ⟨x,hx⟩).val else 0
  have inj : Set.InjOn c (↑S : Set E) := by
    intro x hx y hy d
    change x ∈ S at hx
    change y ∈ S at hy
    unfold c at d
    rw [dif_pos hx,dif_pos hy] at d
    exact congrArg Subtype.val (S.equivFin.injective (Fin.ext d))
  let p := fun x => toLex (r x,c (f.point n x))
  let v := Timeline.index (S.image p) ∘ p
  have ties (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      v x = v y ↔ f.point n x = f.point n y := by
    constructor
    · intro e
      have j : p x = p y := (index_strict (S.image p)).injOn
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) e
      exact inj (f.sub n x hx) (f.sub n y hy) (congrArg (Prod.snd ∘ ofLex) j)
    · intro e
      have g := (h.ties x hx y hy).mpr (f.next n x y e)
      simp only [v,Function.comp_apply,p,e,g]
  have prior (x) (hx : x ∈ S) (y) (hy : y ∈ S) (le : v x ≤ v y) : r x ≤ r y := by
    by_contra! e
    have d : p y < p x := Prod.Lex.toLex_lt_toLex.mpr (.inl e)
    exact le.not_gt (index_strict (S.image p) (mem_image_of_mem _ hy) (mem_image_of_mem _ hx) d)
  refine ⟨v,ties,?_⟩
  intro t le x hx y hy z hz l u e
  rcases le.eq_or_lt with rfl|a
  · have eq := (ties _ hx _ hz).mpr e
    exact (ties _ hx _ hy).mp (le_antisymm l (u.trans_eq eq.symm))
  exact h.between _ a x hx y hy z hz (prior _ hx _ hy l) (prior _ hy _ hz u) e

theorem ranks (f : NetTree S) : ∃ r, Compatible f 0 r := by
  obtain ⟨t,a⟩ := f.root
  have start : Compatible f t (fun _ => 0) := by
    refine ⟨fun x hx y hy => iff_of_true rfl (a x hx y hy),?_⟩
    exact fun _ l _ hx _ hy _ _ _ _ _ => f.coarser l (a _ hx _ hy)
  have imp (n) : (∃ r, Compatible f n r) → ∃ r, Compatible f 0 r := by
    induction n with
    | zero => exact id
    | succ n ih =>
      rintro ⟨r,h⟩
      exact ih (refine h)
  exact imp t ⟨_,start⟩

theorem Compatible.inj (h : Compatible f 0 r) : Set.InjOn r (↑S : Set E) := by
  intro x hx y hy e
  simpa only [f.first] using (h.ties _ hx _ hy).mp e

end
end Voronoi.Orders.Space
