import Voronoi.Endpoint.Order

/-!
# Nested nets in the usual order on the real line
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

/-- The leftmost available center is a monotone choice. -/
theorem orderedThin (S : Finset ℝ) (a : ℝ) (pa : 0 < a) :
    ∃ f : ℝ → ℝ, (∀ x ∈ S, f x ∈ S ∧ dist (f x) x ≤ a) ∧
      (∀ x ∈ S, ∀ y ∈ S, f x ≠ f y → a ≤ dist (f x) (f y)) ∧
      MonotoneOn f (↑S : Set ℝ) := by
  obtain ⟨g,m,h⟩ := thin S a pa
  let T (x : ℝ) := (S.image g).filter fun z => dist z x ≤ a
  have n (x) (hx : x ∈ S) : (T x).Nonempty :=
    ⟨g x,mem_filter.mpr ⟨mem_image_of_mem _ hx,(m _ hx).2⟩⟩
  choose! f mem left using fun x hx => exists_min_image (T x) id (n x hx)
  have spec (x) (hx : x ∈ S) := mem_filter.mp (mem x hx)
  refine ⟨f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,r⟩ := mem_image.mp (spec x hx).1
    exact ⟨r ▸ (m y hy).1,(spec x hx).2⟩
  · intro x hx y hy d
    obtain ⟨u,hu,r⟩ := mem_image.mp (spec x hx).1
    obtain ⟨v,hv,s⟩ := mem_image.mp (spec y hy).1
    rw [← r,← s] at d ⊢
    exact h u hu v hv d
  · intro x hx y hy le
    by_contra! gt
    apply gt.not_ge
    apply left x hx
    refine mem_filter.mpr ⟨(spec y hy).1,?_⟩
    have d := (spec x hx).2
    have e := (spec y hy).2
    rw [Real.dist_eq,abs_le] at d e ⊢
    constructor <;> linarith

theorem lineTree (S : Finset ℝ) : ∃ f : NetTree S, ∀ t, MonotoneOn (f.point t) (↑S : Set ℝ) := by
  obtain ⟨a,pa,sep⟩ := spacing S
  let s (t : ℕ) := (2:ℝ)^t*a
  have p (t) : 0 < s t := by unfold s; positivity
  have eq (t) : s (t+1) = 2*s t := by unfold s; ring
  choose f move far mono using fun t => orderedThin S (s (t+1)) (p _)
  let g : ℕ → ℝ → ℝ := Nat.rec id (fun t w => f t ∘ w)
  have mem (t : ℕ) (x : ℝ) (hx : x ∈ S) : g t x ∈ S := by
    induction t with
    | zero => exact hx
    | succ t ih => exact (move t _ ih).1
  refine ⟨⟨s,p,eq,g,fun _ => rfl,mem,?_,?_,fun t _ _ h => congrArg (f t) h⟩,?_⟩
  · intro t x hx
    induction t with
    | zero => exact (dist_self _).trans_le (by have := p 0; positivity)
    | succ t ih =>
      change dist (f t (g t x)) x ≤ _
      linarith only [dist_triangle (f t (g t x)) (g t x) x,(move t _ (mem t x hx)).2,ih,eq t]
  · rintro (_|t) x hx y hy ne
    · simpa [g,s] using sep x hx y hy ne
    · exact far t _ (mem t x hx) _ (mem t y hy) ne

  · intro t
    change MonotoneOn (g t) _
    induction t with
    | zero => exact fun _ _ _ _ l => l
    | succ t ih => exact fun x hx y hy l => mono t (mem t x hx) (mem t y hy) (ih hx hy l)

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {p : α → ι → ℝ}

theorem lineGrid (d : ∀ x, Function.Injective (p x)) :
    ∃ g : Grid p, ∀ x i j, g.clock x i ≤ g.clock x j ↔ p x i ≤ p x j := by
  let T := (univ : Finset α).biUnion fun x => univ.image (p x)
  have m (x i) : p x i ∈ T := mem_biUnion.mpr
    ⟨x,mem_univ _,mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨f,h⟩ := lineTree T
  choose v cmp using fun x => permutation (index T ∘ p x)
    (fun i j e => d x ((index_strict T).injOn (m x i) (m x j) e))
  have o (x i j) : v x i ≤ v x j ↔ p x i ≤ p x j :=
    (cmp x i j).trans ((index_strict T).le_iff_le (m x i) (m x j))
  refine ⟨⟨T,f,m,d,v,?_⟩,o⟩
  intro x i j l a b t e
  exact le_antisymm (h t (m x i) (m x j) ((o x _ _).mp a))
    ((h t (m x j) (m x l) ((o x _ _).mp b)).trans_eq e.symm)

end
end Voronoi.Joint
