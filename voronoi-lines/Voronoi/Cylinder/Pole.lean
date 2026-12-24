import Voronoi.Cylinder.Density
import Voronoi.Departure.Net

/-!
# Choosing the horizontal direction while preserving the product bound
-/

namespace Voronoi.Cylinder

open Finset Exponent Departure Reach
open Axial (view)
open Nearest Height
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {Z : ι → R3} 
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {G : ι → ι → Prop} {u₀ v₀ : Fin n}

structure Witness (V : Finset ι) (L : ι → Site R3) (O N : R3) (S : ℝ)
    (a b : ι) (ε : ℝ) (X Q : R3) : Prop where
  spot : Axial.Spot ∅ L N a b ε X Q
  reach : ‖h N (X-Q)‖ ≤ S
  first : ‖(L a).foot X-O‖ ≤ S
  last : ‖(L b).foot X-O‖ ≤ S
  product : S*‖(L b).foot X-(L a).foot X‖ ≤ ε*‖h N (X-Q)‖^2
  strict : ∀ i ∈ V, i ≠ a → i ≠ b → (L i).score X < (L a).score X

def Step (V : Finset ι) (L : ι → Site R3) (O N : R3) (S : ℝ) (a b : ι) (ε A B : ℝ) :=
  ∃ X Q, Witness V L O N S a b ε X Q ∧ Polar.slope N (X-Q) ∈ Set.Icc A B

def Code (V : Finset ι) (L : ι → Site R3) (O : R3) (f : Frame R3) (S : ℝ) (a b : ι)
    (ε A B : ℝ) :=
  ∃ X Q, Witness V L O f.N S a b ε X Q ∧ Polar.slope f.N (X-Q) ∈ Set.Icc A B ∧
    ‖Polar.ray f.N (X-Q)-f.T‖ < ε

namespace Witness
variable (w₀ : Witness V L O N S a b ε X Q)
include w₀

theorem flip : Witness V L O N S b a ε X Q := by
  refine ⟨w₀.spot.flip,w₀.reach,w₀.last,w₀.first,?_,
    fun i m u v => (w₀.strict _ m v u).trans_eq w₀.spot.tie.symm⟩
  rw [norm_sub_rev]
  exact w₀.product

theorem face (same : ∀ i, (L i).Same (L' i)) : Witness V L' O N S a b ε X Q := by
  refine ⟨w₀.spot.face same,w₀.reach,?_,?_,?_,?_⟩
  · rw [(same a).foot]
    exact w₀.first
  · rw [(same b).foot]
    exact w₀.last
  · rw [(same b).foot,(same a).foot]
    exact w₀.product
  intro i m u v
  rw [(same i).score,(same a).score]
  exact w₀.strict _ m u v

end Witness

theorem epsilon (C : Gauge) : 1000*C.ε ≤ slack := by
  unfold slack
  linarith only [C.small,C.pos]

theorem angle (C : Gauge) : 16*C.ε ≤ cap := by
  unfold cap
  linarith only [C.small,C.pos]

namespace Code

theorem flip (w₀ : Code V L O f S a b ε A B) : Code V L O f S b a ε A B := by
  obtain ⟨X,Q,w,g⟩ := w₀
  exact ⟨X,Q,w.flip,g⟩

theorem face (w₀ : Code V L O f S a b ε A B) (same : ∀ i, (L i).Same (L' i)) :
    Code V L' O f S a b ε A B := by
  obtain ⟨X,Q,w,g⟩ := w₀
  exact ⟨X,Q,w.face same,g⟩

variable (w₀ : Code V L O f S a b C.ε A B)
include w₀

theorem tilt : |inner ℝ (L a).u f.N| ≤ 2*B := by
  obtain ⟨_,_,u,h,_⟩ := w₀
  linarith only [h.2,u.spot.tilt f.normN (by linarith only [C.tiny]) (i:=a) (.inl rfl)]

theorem axis (front : 0 ≤ inner ℝ (L a).u f.e)
    (earlier : |inner ℝ (L a).u f.N| ≤ C.ε*(A/32)) :
    ‖(L a).u-f.e‖ ≤ cap := by
  obtain ⟨_,_,u,h,m⟩ := w₀
  exact (u.spot.axis C.pos C.tiny m (.inl rfl) front (by
    linarith only [earlier,mul_le_mul_of_nonneg_left h.1 C.pos.le,mul_pos C.pos u.spot.pos])).trans
    (angle C)

end Code

end
end Voronoi.Cylinder
