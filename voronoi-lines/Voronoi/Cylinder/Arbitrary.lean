import Voronoi.Cylinder.Perturb

/-!
# The count with no direction or position hypotheses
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

open Filter Nearest
open scoped Topology

theorem directed (P : Net C) (hn : windows P = n)
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₀ k) (valid : ∀ k, l₀ k ≤ z₀ k)
    (cap : ∀ k, 2*z₀ k ≤ C.ε)
    (gap : ∀ ⦃k j⦄, k < j → 8*C.K*z₀ k ≤ l₀ j)
    (D : Axial.Directions V L)
    (ends : E ⊆ V ×ˢ V) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ e ∈ E, ∀ k, Across V L O N S e.1 e.2 (C.ε/16) (l₀ k) (z₀ k)) :
    E.card ≤ cost P * V.card := by
  refine count (l₀:=fun k => l₀ k/4) (z₀:=fun k => 2*z₀ k) (S:=2*S) (O:=O)
    P hn unit ⟨fun k => div_pos (pos _) (by norm_num),?_,cap,?_⟩ D ends ne
    (fun e h k => (obs e h k).step unit (pos k) (cap k))
  · intro k
    linarith only [pos k,valid k]
  · intro k j lt
    linarith only [gap lt]

theorem arbitrary [Fintype ι] (P : Net C) (hn : windows P = n)
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₀ k) (valid : ∀ k, l₀ k ≤ z₀ k)
    (cap : ∀ k, z₀ k ≤ C.ε/64)
    (gap : ∀ ⦃k j⦄, k < j → 32*C.K*z₀ k ≤ l₀ j)
    (d : Arbitrary.Distinct L) (ends : E ⊆ V ×ˢ V) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ e ∈ E, ∀ k, Across V L O N S e.1 e.2 (C.ε/64) (l₀ k) (z₀ k)) :
    E.card ≤ cost P * V.card := by
  have keep : ∀ᶠ L' in 𝓝 L, ∀ e ∈ E, ∀ k,
      Across V L' O N (2*S) e.1 e.2 (C.ε/16) (l₀ k/2) (2*z₀ k) := by
    refine E.eventually_all.mpr fun e h => eventually_all.mpr fun k => ?_
    have w := obs e h k
    rw [show C.ε/64 = C.ε/16/4 by ring] at w
    exact w.perturb d (ne _ h) (by linarith only [C.pos]) (pos k)
  obtain ⟨L',u,g⟩ := mem_closure_iff_nhds.mp (generic_dense L) _ keep
  have sk := (show Generic L' from g).skew
  have ang : Axial.Directions V L' := by
    intro i j _ _ h
    have self (a : ι) : (L' a).Same (L' a) := ⟨rfl,.inl rfl⟩
    exact ⟨sk.different h (self i) (self j),sk.different h (self i) (self j).reverse⟩
  refine directed (l₀:=fun k => l₀ k/2) (z₀:=fun k => 2*z₀ k)
    P hn unit (fun k => half_pos (pos k)) ?_ ?_ ?_ ang ends ne u
  · intro k
    linarith only [pos k,valid k]
  · intro k
    linarith only [cap k,C.pos]
  · intro k j lt
    linarith only [gap lt]

end
end Voronoi.Cylinder
