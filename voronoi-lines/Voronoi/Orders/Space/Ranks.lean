import Voronoi.Log.Heavy
import Voronoi.Timeline.Partition

/-!
# Ordering the points so that every cell is consecutive
-/

namespace Voronoi.Orders.Space

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

variable {E Z ι : Type} [LinearOrder ι]
variable {S : Finset E} {T U : Finset ι} {V : ι → Finset E}
variable {r : E → ℕ} {a b k n t u D : ℕ} {K R : ℝ}

open Voronoi.Timeline

/-- A hierarchy of tagged cells. No distances between tags are required. -/
structure Partitions (S : Finset E) (Z : Type) where
  point : ℕ → E → Z
  first : Set.InjOn (point 0) (↑S : Set E)
  next : ∀ t, ∀ x ∈ S, ∀ y ∈ S, point t x = point t y → point (t+1) x = point (t+1) y
  root : ∃ t, ∀ x ∈ S, ∀ y ∈ S, point t x = point t y

variable {f : Partitions S Z}

theorem Partitions.coarser {x y : E} (g : Partitions S Z) (hx : x ∈ S) (hy : y ∈ S)
    (le : t ≤ u) (e : g.point t x = g.point t y) : g.point u x = g.point u y := by
  induction u,le using Nat.le_induction with
  | base => exact e
  | succ u _ ih => exact g.next _ _ hx _ hy ih

/-- At scale n the equal ranks are exactly the cells of the partition.
Every coarser cell already forms a block. -/
structure Compatible (f : Partitions S Z) (n : ℕ) (r : E → ℕ) : Prop where
  ties : ∀ x ∈ S, ∀ y ∈ S, r x = r y ↔ f.point n x = f.point n y
  between : ∀ t, n ≤ t → ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x ≤ r y → r y ≤ r z →
    f.point t x = f.point t z → f.point t x = f.point t y

theorem refine (h : Compatible f (n+1) r) : ∃ v, Compatible f n v := by
  let T := S.image (f.point n)
  let c (x : Z) := if hx : x ∈ T then (T.equivFin ⟨x,hx⟩).val else 0
  have inj : Set.InjOn c (↑T : Set Z) := by
    intro x hx y hy d
    change x ∈ T at hx
    change y ∈ T at hy
    unfold c at d
    rw [dif_pos hx,dif_pos hy] at d
    exact congrArg Subtype.val (T.equivFin.injective (Fin.ext d))
  let p := fun x => toLex (r x,c (f.point n x))
  let v := Timeline.index (S.image p) ∘ p
  have ties (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      v x = v y ↔ f.point n x = f.point n y := by
    constructor
    · intro e
      have j : p x = p y := (index_strict (S.image p)).injOn
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) e
      exact inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (congrArg (Prod.snd ∘ ofLex) j)
    · intro e
      have g := (h.ties x hx y hy).mpr (f.next n x hx y hy e)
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

theorem Partitions.ranks (f : Partitions S Z) : ∃ r, Compatible f 0 r := by
  obtain ⟨t,a⟩ := f.root
  have start : Compatible f t (fun _ => 0) := by
    refine ⟨fun x hx y hy => iff_of_true rfl (a x hx y hy),?_⟩
    exact fun _ l _ hx _ hy _ _ _ _ _ => f.coarser hx hy l (a _ hx _ hy)
  have imp (n) : (∃ r, Compatible f n r) → ∃ r, Compatible f 0 r := by
    induction n with
    | zero => exact id
    | succ n ih =>
      rintro ⟨r,h⟩
      exact ih (refine h)
  exact imp t ⟨_,start⟩

theorem Compatible.inj (h : Compatible f 0 r) : Set.InjOn r (↑S : Set E) := by
  intro x hx y hy e
  exact f.first hx hy ((h.ties _ hx _ hy).mp e)

variable [MetricSpace E]

def roundCells (f : NetTree S) : Partitions S E where
  point := f.point
  first := fun x _ y _ h => by simpa only [f.first] using h
  next := fun t x _ y _ => f.next t x y
  root := f.root

theorem ranks (f : NetTree S) : ∃ r, Compatible (roundCells f) 0 r :=
  (roundCells f).ranks

end
end Voronoi.Orders.Space
