import Voronoi.Offers.Choice

/-!
# Selecting representatives without increasing the edge count
-/

namespace Voronoi.Offers

open Finset Exponent Departure Axial Farthest
open scoped Classical
noncomputable section

variable {ι κ : Type} {V : Finset ι} {p : ι → κ} {Z : ι → R3} {r : ι → ℕ}
variable {a b d i j : ι} {x y z : κ} {L : κ → Site R3} {T : κ → R3}
variable {w : κ → κ → ι} {N Q X : R3} {ε δ ρ : ℝ} {C : Departure.Gauge}
variable {n m q : ℕ} {l u : Fin n → ℝ} {G F : κ → κ → Prop}
variable {E : Finset (κ × κ)}
open Height

def liftEdge (w : κ → κ → ι) (e : κ × κ) := (w e.1 e.2,w e.2 e.1)

def Matches (V : Finset ι) (p : ι → κ) (Z : ι → R3) (r : ι → ℕ)
    (L : κ → Site R3) (N : R3) (ε : ℝ) (l u : Fin n → ℝ)
    (w : κ → κ → ι) (E : Finset (κ × κ)) :=
  ∀ e ∈ E, Chosen V p Z r L N e.1 e.2 ε l u (w e.1 e.2) (w e.2 e.1)

theorem assignment [Nonempty ι] {forward : κ → κ → Prop}
    (pr : ∀ i ∈ V, ∀ b, 0 ≤ b → Private p Z V r i b)
    (many : 0 < n) (pos : 0 < ε)
    (roles : ∀ e ∈ E, forward e.1 e.2 ∧ ¬forward e.2 e.1)
    (obs : ∀ e ∈ E, Offered V p Z L N e.1 e.2 ε l u) :
    ∃ w, Matches V p Z r L N (2*ε) l u w E := by
  choose! A B g using (fun e h => (obs e h).select pr many pos)
  refine ⟨fun x y => if forward x y then A (x,y) else B (y,x),?_⟩
  rintro ⟨x,y⟩ e
  obtain ⟨a,b⟩ := roles _ e
  change forward x y at a
  change ¬forward y x at b
  simp only [if_pos a,if_neg b]
  exact g (x,y) e

namespace Matches
variable (h₀ : Matches V p Z r L N ε l u w E)
include h₀

theorem inj : Set.InjOn (liftEdge w) (E : Set (κ × κ)) := by
  have inv (e) (m : e ∈ E) : Prod.map p p (liftEdge w e) = e :=
    Prod.ext (h₀ _ m).first (h₀ _ m).last
  intro a ha b hb eq
  exact (inv a ha).symm.trans ((congrArg (Prod.map p p) eq).trans (inv b hb))

variable [DecidableEq ι]

theorem ends : E.image (liftEdge w) ⊆ V ×ˢ V := by
  intro e m
  obtain ⟨d,k,rfl⟩ := mem_image.mp m
  exact mem_product.mpr ⟨(h₀ _ k).left,(h₀ _ k).right⟩

theorem allow (ne : ∀ e ∈ E, e.1 ≠ e.2) :
    ∀ e ∈ E.image (liftEdge w), (route V p Z r w).join e.1 e.2 := by
  intro e m
  obtain ⟨d,k,rfl⟩ := mem_image.mp m
  have t := h₀ d k
  refine ⟨?_,?_,?_,t.safe,t.reverse⟩
  · exact fun eq => ne d k (t.first.symm.trans (eq.trans t.last))
  · exact congrArg₂ w t.first t.last
  exact congrArg₂ w t.last t.first

theorem see :
    ∀ e ∈ E.image (liftEdge w), ∀ k, Across ((route V p Z r w).others e.1 e.2)
      (L ∘ p) Z N e.1 e.2 ε (l k) (u k) := by
  intro e m k
  obtain ⟨d,a,rfl⟩ := mem_image.mp m
  have t := h₀ d a
  change Across (others V p (p (w d.1 d.2)) (p (w d.2 d.1))) _ _ _ _ _ _ _ _
  rw [t.first,t.last]
  exact t.across k

end Matches

end
end Voronoi.Offers
