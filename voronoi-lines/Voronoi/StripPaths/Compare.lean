import Voronoi.StripPaths.Transport

/-!
# The two endpoint coordinates for paths with disjoint projections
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

def Across (S : Set E) (φ : E → ℂ) (u v : ℝ) (P Q : E) :=
  JoinedIn S Q P ∧ (φ Q).im = u ∧ (φ P).im = v ∧
  ∀ Z ∈ S, u ≤ (φ Z).im ∧ (φ Z).im ≤ v

theorem Across.ordered (p : Across S φ u v P Q) (q : Across T φ u v R W)
    (c : Continuous φ) (d : ∀ X ∈ S, ∀ Y ∈ T, φ X ≠ φ Y)
    (l : (φ Q).re < (φ W).re) : (φ P).re < (φ R).re := by
  obtain ⟨⟨f,h⟩,x,z,a⟩ := p
  obtain ⟨⟨g,i⟩,y,w,b⟩ := q
  have m : Miss (φ ∘ f) (φ ∘ g) :=
    ⟨c.comp f.continuous,c.comp g.continuous,fun s t => d _ (h s) _ (i t)⟩
  have e := StripPaths.ordered m (u:=u) (v:=v) (fun t => a _ (h t)) (fun t => b _ (i t))
  simpa [x,y,z,w] using e (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)

theorem Across.product (p : Across S φ u v P Q) (q : Across T φ u v R W)
    (c : Continuous φ) (d : ∀ X ∈ S, ∀ Y ∈ T, φ X ≠ φ Y) :
    0 < ((φ R).re-(φ P).re)*((φ W).re-(φ Q).re) := by
  have ne : (φ W).re ≠ (φ Q).re := fun e => d _ p.1.source_mem _ q.1.source_mem
    (Complex.ext e.symm (p.2.1.trans q.2.1.symm))
  rcases ne.lt_or_gt with l|l
  · exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (q.ordered p c (fun _ x _ y => (d _ y _ x).symm) l)) (sub_neg.mpr l)
  exact mul_pos (sub_pos.mpr (p.ordered q c d l)) (sub_pos.mpr l)

end
end Voronoi.StripPaths
