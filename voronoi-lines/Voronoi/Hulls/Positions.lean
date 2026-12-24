import Voronoi.Spans.Count
import Voronoi.Anchors.Spatial
import Voronoi.Guard.Count

/-!
# Ordering marks by the last contact in a traversal of the feet
-/

namespace Voronoi.Hulls

open Finset Exponent Exponent.Count Nearest Budget Orders Short Anchors
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k : Finset S.label} {x y : S.label}
variable {ι β : Type} [Fintype ι] [LinearOrder ι]
variable {A : Finset R3} {f : Grid A} {w : R3 → ℕ} {g : ι → Finset S.label} {a : ι → ι}
variable {p : ι → R3} {t u : ι} {b D C K L n m : ℕ} {X Y Z : R3}

/-- The order on the marks is a refinement of the order on their
last contacts. The interval starts at the first time whose last
contact reaches the span of this mark. -/
structure Positions (S : Sample R3 χ) (w : R3 → ℕ) (g : ι → Finset S.label)
    (a : ι → ι) (p : ι → R3) : Prop where
  mem : ∀ t, g t ∈ S.M
  low : ∀ t, a t ≤ t
  last : ∀ t, p t ∈ feet S (g t)
  upper : ∀ t, ∀ X ∈ feet S (g t), w X ≤ w (p t)
  ordered : Monotone (w ∘ p)
  first : ∀ t, ∃ X ∈ feet S (g t), w X ≤ w (p (a t))
  before : ∀ ⦃u t⦄, u < a t → ∀ X ∈ feet S (g t), w (p u) < w X

omit [LinearOrder ι] in
theorem make (S : Sample R3 χ) (w : R3 → ℕ) (g : ι → Finset S.label)
    (h : ∀ t, g t ∈ S.M) :
    ∃ (_ : LinearOrder ι) (a : ι → ι) (p : ι → R3), Positions S w g a p := by
  have full (i : ι) : (feet S (g i)).Nonempty := by
    obtain ⟨x,hx,_⟩ := (S.s.mark _ (h i)).attained
    exact ⟨_,mem_feet (S:=S) hx⟩
  choose p m b using fun i : ι => exists_max_image _ w (full i)
  let r (i : ι) := toLex (w (p i), Fintype.equivFin ι i)
  have inj : Function.Injective r := fun _ _ e =>
    (Fintype.equivFin ι).injective (congrArg (fun q => (ofLex q).2) e)
  letI : LinearOrder ι := LinearOrder.lift' r inj
  have ord : Monotone (w ∘ p) := by
    intro i j e
    by_contra! no
    exact e.not_gt (show r j < r i from Prod.Lex.lt_iff.mpr (.inl no))
  let T (i : ι) := univ.filter fun j => ∃ X ∈ feet S (g i), w X ≤ w (p j)
  have here (i) : i ∈ T i := mem_filter.mpr ⟨mem_univ _,p i,m i,le_rfl⟩
  let a i := (T i).min' ⟨i,here i⟩
  have pick (i) : a i ∈ T i := min'_mem _ _
  refine ⟨inferInstance,a,p,h,fun t => min'_le _ _ (here t),
    m,b,ord,fun t => (mem_filter.mp (pick t)).2,?_⟩
  intro u t lt X hx
  have ma (m : u ∈ T t) : a t ≤ u := min'_le _ _ m
  exact lt_of_not_ge fun y => lt.not_ge (ma (mem_filter.mpr ⟨mem_univ _,X,hx,y⟩))

end
end Voronoi.Hulls
