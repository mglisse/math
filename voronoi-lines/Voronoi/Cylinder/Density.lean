import Voronoi.Cylinder.Alternation

/-!
# The graph in one frame has linear size
-/

namespace Voronoi.Cylinder

open Finset Exponent Departure Reach
open Axial (view)
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {G : ι → ι → Prop} {u₀ v₀ : Fin n}

def frameSteps := Axial.need (patternFormat.count+1+10)

theorem frameSteps_pos : 0 < frameSteps := by unfold frameSteps Axial.need Axial.halves; omega

theorem Chart.edges (h₀ : Chart V L f l₀ z₀) (many : frameSteps ≤ n)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ ⦃i j⦄, (i,j) ∈ E ∨ (j,i) ∈ E → ∀ k, Event V L f O S (l₀ k) (z₀ k) i j) :
    E.card ≤ 12 * V.card := by
  apply Axial.edge_count (h₀.windows.affine f L) _ _ many ends
  · intro e a b c d ab cb cd ac bd le
    have q : Review V L f O S (l₀ ∘ e) (z₀ ∘ e) a b c d :=
      ⟨h₀.sub e,(mem_product.mp (ends ab)).1,(mem_product.mp (ends ab)).2,
        (mem_product.mp (ends cd)).1,(mem_product.mp (ends cd)).2,
        diff _ ab,ac,diff _ cb,bd,diff _ cd,fun _ => obs (.inl ab) _,
        fun _ => obs (.inl cb) _,fun _ => obs (.inl cd) _,le⟩
    exact q.exclude le_rfl
  · intro e a b c d ab cb cd ac bd le
    have q : Review V L f O S (l₀ ∘ e) (z₀ ∘ e) d c b a :=
      ⟨h₀.sub e,(mem_product.mp (ends cd)).2,(mem_product.mp (ends cd)).1,
        (mem_product.mp (ends ab)).2,(mem_product.mp (ends ab)).1,
        (diff _ cd).symm,bd.symm,(diff _ cb).symm,ac.symm,(diff _ ab).symm,
        fun _ => obs (.inr cd) _,fun _ => obs (.inr cb) _,fun _ => obs (.inr ab) _,
        fun k => ⟨neg_le_neg_iff.mp (le k).2.2,neg_le_neg_iff.mp (le k).2.1,
          neg_le_neg_iff.mp (le k).1⟩⟩
    exact q.exclude le_rfl

end
end Voronoi.Cylinder
