import Voronoi.StripPaths.Compare
import Voronoi.SixEdges.Orders

/-!
# Both sets of labels occur in consecutive blocks
-/

namespace Voronoi.StripPaths

open Finset Exponent Log.Boundary
open scoped Classical
noncomputable section

open Plane
open scoped unitInterval

variable {f g : I → ℂ} {a b c d : ℂ} {u v : ℝ}

variable {E : Type} [TopologicalSpace E] {S T : Set E} {φ : E → ℂ}
variable {P Q R W : E}

variable {α β ι : Type} {V : Finset ι} {x : ι → α} {y : ι → β}
variable {p : α → E} {q : β → E} {F : ι → Set E}

structure Drawing (V : Finset ι) (x : ι → α) (y : ι → β)
    (F : ι → Set E) (φ : E → ℂ) (u v : ℝ) (p : α → E) (q : β → E) : Prop where
  cont : Continuous φ
  paths : ∀ e ∈ V, Across (F e) φ u v (p (x e)) (q (y e))
  pos : ∀ e ∈ V, ∀ z ∈ V, x e ≠ x z → φ (p (x e)) ≠ φ (p (x z))
  neg : ∀ e ∈ V, ∀ z ∈ V, y e ≠ y z → φ (q (y e)) ≠ φ (q (y z))
  disjoint : ∀ e ∈ V, ∀ z ∈ V, x e ≠ x z → y e ≠ y z →
    ∀ X ∈ F e, ∀ Y ∈ F z, φ X ≠ φ Y

theorem signs {a b c d : ℝ} (pos : a ≠ c ∨ b ≠ d)
    (same : a ≠ c → b ≠ d → 0 < (c-a)*(d-b)) :
    (a ≠ c → 0 < (c+d-(a+b))*(c-a)) ∧ (b ≠ d → 0 < (c+d-(a+b))*(d-b)) := by
  rcases eq_or_ne a c with rfl|e
  · have g := pos.resolve_left (not_not.mpr rfl)
    exact ⟨fun z => (z rfl).elim,fun _ => by simpa [sq] using sq_pos_of_ne_zero (sub_ne_zero.mpr g.symm)⟩
  rcases eq_or_ne b d with rfl|h
  · exact ⟨fun _ => by simpa [sq] using sq_pos_of_ne_zero (sub_ne_zero.mpr e.symm),
      fun z => (z rfl).elim⟩
  constructor <;> intro _ <;> nlinarith only [same e h,sq_nonneg (c-a),sq_nonneg (d-b)]

theorem Drawing.blocks (g : Drawing V x y F φ u v p q) :
    ∃ t : ι → ℝ, Comparisons.Consecutive V t x ∧ ∀ i j, i ≠ j → Height.Split V t y i j := by
  let a i := (φ (p i)).re
  let b j := (φ (q j)).re
  have l (e) (m : e ∈ V) (z) (w : z ∈ V) (d : x e ≠ x z) : a (x e) ≠ a (x z) :=
    fun h => g.pos e m z w d (Complex.ext h ((g.paths e m).2.2.1.trans (g.paths z w).2.2.1.symm))
  have r (e) (m : e ∈ V) (z) (w : z ∈ V) (d : y e ≠ y z) : b (y e) ≠ b (y z) :=
    fun h => g.neg e m z w d (Complex.ext h ((g.paths e m).2.1.trans (g.paths z w).2.1.symm))
  have s (e) (m : e ∈ V) (z) (w : z ∈ V)
      (d : a (x e) ≠ a (x z)) (h : b (y e) ≠ b (y z)) :
      0 < (a (x z)-a (x e))*(b (y z)-b (y e)) :=
    (g.paths e m).product (g.paths z w) g.cont
      (g.disjoint _ m _ w (mt (congrArg a) d) (mt (congrArg b) h))
  refine ⟨fun e => a (x e)+b (y e),Height.consecutive ?_,?_⟩
  · intro i j d
    apply Height.split_of_signed (m:=a j-a i)
    rintro e m rfl z w rfl
    have t := l e m z w d
    exact (signs (Or.inl t) (s e m z w)).1 t
  intro i j d
  apply Height.split_of_signed (m:=b j-b i)
  rintro e m rfl z w rfl
  have t := r e m z w d
  exact (signs (Or.inr t) (s e m z w)).2 t

end
end Voronoi.StripPaths
