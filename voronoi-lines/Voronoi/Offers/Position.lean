import Voronoi.Offers.Assign
import Voronoi.Departure.Look

/-!
# Moving the two endpoints to earlier copies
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

/-- The selected point is within ρ of a given offer T x. -/
structure Place (V : Finset ι) (p : ι → κ) (Z : ι → R3) (r : ι → ℕ)
    (ρ : ℝ) (T : κ → R3) (x : κ) (a : ι) : Prop where
  mem : a ∈ V
  label : p a = x
  near : dist (T x) (Z a) ≤ ρ
  first : Alone p Z V r a ρ

theorem place (pr : ∀ i ∈ V, ∀ b, 0 ≤ b → Private p Z V r i b)
    (cert : ∃ i ∈ V, p i = x ∧ Z i = T x) (pos : 0 ≤ ρ) :
    ∃ a, Place V p Z r ρ T x a := by
  obtain ⟨i,m,e,t⟩ := cert
  obtain ⟨a,k,u,d,g⟩ := pr i m _ pos
  exact ⟨a,k,u.trans e,t ▸ d,g⟩

def others (V : Finset ι) (p : ι → κ) (x y : κ) :=
  V.filter fun i => p i ≠ x ∧ p i ≠ y

theorem Place.center (d : Place V p Z r ρ T x a)
    (v : Look (V.image p) L T N x y ε X Q) (w : ε*‖h N (X-Q)‖ = ρ) :
    dist (Z a) Q ≤ 3*ρ := by
  have t := dist_triangle (Z a) (T x) Q
  rw [dist_comm (Z a) (T x)] at t
  linarith only [t,d.near,dist_triangle_left (T x) Q ((L x).foot X),
    v.small _ (.inl rfl),v.anchor _ (.inl rfl),w]

theorem replace (v : Look (V.image p) L T N x y ε X Q)
    (f : Place V p Z r ρ T x a) (g : Place V p Z r ρ T y b)
    (small : ρ ≤ ε*‖h N (X-Q)‖) (ok : 0 < ε) :
    Look (others V p x y) (L ∘ p) Z N a b (2*ε) X Q := by
  have s (i) (t : i = a ∨ i = b) :
      (p i = x ∨ p i = y) ∧ dist (T (p i)) (Z i) ≤ ρ := by
    rcases t with rfl|rfl
    · exact ⟨.inl f.label,by rw [f.label]; exact f.near⟩
    exact ⟨.inr g.label,by rw [g.label]; exact g.near⟩
  refine ⟨v.height,v.pos,v.cap.trans (by linarith only [ok]),?_,?_,?_,?_⟩
  · intro i t
    exact (v.small _ (s i t).1).trans
      (mul_le_mul_of_nonneg_right (by linarith only [ok]) (norm_nonneg _))
  · intro i t
    rw [Function.comp_apply]
    linarith only [dist_triangle ((L (p i)).foot X) (T (p i)) (Z i),v.anchor _ (s i t).1,
      (s i t).2,small]
  · rw [Function.comp_apply,Function.comp_apply,f.label,g.label,v.tie]
  intro i m _ _
  obtain ⟨e,u,t⟩ := mem_filter.mp m
  rw [Function.comp_apply,Function.comp_apply,f.label]
  exact v.strict _ (mem_image_of_mem _ e) u t

end
end Voronoi.Offers
