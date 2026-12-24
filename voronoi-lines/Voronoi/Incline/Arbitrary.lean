import Voronoi.Incline.Perturb

/-!
# The count with no assumptions on the positions of the lines
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {k₀ : Fin n}

open Filter
open scoped Topology

variable {l₁ z₁ : Fin steps → ℝ}

theorem arbitrary [Fintype ι] [LinearOrder ι]
    (pos : 0 < H) (low : ∀ k, H ≤ l₁ k) (valid : ∀ k, l₁ k ≤ z₁ k)
    (cap : ∀ k, z₁ k ≤ C.ε/2)
    (gap : ∀ ⦃k j⦄, k < j → 8*C.K*z₁ k ≤ l₁ j)
    (d : Arbitrary.Distinct L) (size : V.card ≤ m)
    (ends : E ⊆ V ×ˢ V) (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ e ∈ E, ∀ k, Step V L O N e.1 e.2 (C.ε/2) H (l₁ k) (z₁ k)) :
    E.card ≤ cost m * V.card := by
  have keep : ∀ᶠ S in 𝓝 L, ∀ e ∈ E, ∀ k,
      Step V S O N e.1 e.2 C.ε H (l₁ k/2) (2*z₁ k) :=
    E.eventually_all.mpr fun e h => eventually_all.mpr fun k =>
      (obs e h k).perturb d (ne _ h) C.pos pos (pos.trans_le (low k))
  obtain ⟨S,u,g⟩ := mem_closure_iff_nhds.mp (generic_dense L) _ keep
  have sk := (show Nearest.Generic S from g).skew
  refine scheduled (C:=C) (l₁:=fun k => l₁ k/2) (z₁:=fun k => 2*z₁ k)
    rfl pos ?_ ?_ ?_ ?_ sk size ends ne u
  · intro k
    linarith only [low k]
  · intro k
    linarith only [low k,valid k,pos]
  · intro k
    linarith only [cap k]
  intro k j lt
  linarith only [gap lt]

def coeff :=
  2^Bundle.needed * (4*spanCost*((Spatial.packing R3 8).choose*2+1)) * coverCost * 300 + 1

theorem price (n : ℕ) :
    cost n ≤ coeff * (Nat.log 2 (Budget.levels n)+2) := by
  let d := 2^Bundle.needed * (4*spanCost*((Spatial.packing R3 8).choose*2+1)) * coverCost
  have a : cost n = d*(Postorder.cost n+1) := by
    unfold cost frameCost density Postorder.density d
    ring
  rw [a]
  exact (Nat.mul_le_mul_left d (postprice n)).trans (by
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    unfold coeff d
    omega)

theorem bound (pos : 1 ≤ n) (le : q ≤ cost n * m) :
    (q:ℝ) ≤ Repetition.constant coeff 0 1 * m * (1+Real.log (1+Real.log (n:ℝ))) := by
  have h : q ≤ coeff * (((Nat.log 2 (Budget.levels n)+2)^1 * (Budget.levels n)^0) * m) := by
    rw [pow_one,pow_zero,mul_one,← mul_assoc]
    exact le.trans (Nat.mul_le_mul_right _ (price n))
  simpa only [pow_zero,mul_one,pow_one] using Repetition.convert_count pos h

end
end Voronoi.Incline
