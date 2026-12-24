import Voronoi.Departure.Robust

/-!
# A single generic configuration realizes all the required pair ties
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

open Nearest Height Book
variable {B : Book ι n} {u : Fin n} {U : ι → ι → ℝ}
variable {x₀ y₀ D θ β y : ℝ} {S : ι → Site R3}
variable {C : Gauge}

open Filter
open scoped Topology

theorem Net.arbitrary [Fintype ι] [LinearOrder ι] (A : Net C) {l₀ z₀ : Fin A.steps → ℝ}
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₀ k) (valid : ∀ k, l₀ k ≤ z₀ k)
    (gap : ∀ ⦃k j⦄, k < j → C.K*z₀ k ≤ l₀ j)
    (d : Arbitrary.Distinct L) (size : V.card ≤ m)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ e ∈ E, ∀ k, Across V L Z N e.1 e.2 (C.ε/2) (l₀ k) (z₀ k)) :
    E.card ≤ A.cost m * V.card := by
  have keep : ∀ᶠ S in 𝓝 L, ∀ e ∈ E, ∀ k,
      Across V S (projected S Z) N e.1 e.2 C.ε (l₀ k) (z₀ k) :=
    E.eventually_all.mpr fun e h => eventually_all.mpr fun k =>
      (obs e h k).perturb d (diff e h) C.pos
  obtain ⟨S,u,g⟩ := mem_closure_iff_nhds.mp (generic_dense L) _ keep
  have sk := (show Generic S from g).skew
  have ang : Directions V S := by
    intro i j _ _ ne
    have self (a : ι) : (S a).Same (S a) := ⟨rfl,.inl rfl⟩
    exact ⟨sk.different ne (self i) (self j),sk.different ne (self i) (self j).reverse⟩
  exact A.count unit pos valid gap ang (fun _ _ => Arbitrary.foot_self _ _) size ends
    (fun _ h => sk.disjoint _ _ (diff _ h) _ _) u

end
end Voronoi.Departure
