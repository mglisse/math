import Voronoi.Short.Stages
import Voronoi.Orders.Scalar
import Voronoi.Orders.Spatial

/-!
# Geometric tests for one ordered partition
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}
variable {P Q W : ℕ → Sample R3 χ → Prop} {u v : ℕ}

namespace Feasible

/-- The order on the groups may depend on the representative points.
The test requires no information about the ordering within a group. -/
theorem step (next : Feasible a Q) (b : ℕ) (pl : Slow l)
    (plan : ∀ q S, q = levels S.n → P q S →
      ∃ (κ : Type) (_ : LinearOrder κ) (z : Finset S.label → κ),
        Timeline.Limit univ (Timeline.contract z (occurrences S.M)) b (l q) ∧
        ∀ i ∈ S.M, Represents (Q q) (S.piece z i)) : Feasible a P := by
  obtain ⟨B,f,x,y,t⟩ := next
  have g := x.mul (((slow b).mul (pl.add (Slow.const 1))).add (Slow.const 1))
  refine ⟨B,_,g,fun h => Nat.succ_le_of_lt (Nat.mul_pos (y h) (Nat.succ_pos _)),?_⟩
  intro q S e p
  obtain ⟨κ,_,z,l,r⟩ := plan q S e p
  have a : S.M.card ≤ 2^q := by rw [e]; exact S.size.trans (levels_large _).le
  refine Divided.stage (y q) (layer (valid b q) a l) (occupied z ?_)
  intro i hi
  exact at_rep (t q) (S:=S.piece z i) e (r i hi)

theorem ordered (next : Feasible a Q) (b : ℕ) (pl : Slow l)
    (plan : ∀ q S, P q S → ∃ z : Finset S.label → ℤ,
      (∀ w : Blocks ℤ b, Sparse univ (w.record (occurrences S.M) z) q (l (levels S.n))) ∧
      ∀ i ∈ S.M, Represents (Q q) (S.piece z i)) : Feasible a P := by
  refine step next b pl.density ?_
  intro q S eq p
  obtain ⟨z,t,d⟩ := plan q S p
  subst q
  exact ⟨ℤ,inferInstance,z,scalar S.rank_size t,d⟩

theorem spatial_in (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (next : Feasible a Q) (pk : 0 < K) (b : ℕ) (pl : Slow l)
    (plan : ∀ q S, P q S → ∃ z : Finset S.label → E,
      (∀ i ∈ S.M, ∀ w : Annuli b K,
        Sparse univ (w.record (occurrences S.M) z i) q (l (levels S.n))) ∧
      ∀ i ∈ S.M, Represents (Q q) (S.piece z i)) : Feasible a P := by
  obtain ⟨D,s⟩ := Spatial.packing E (8*K+2)
  obtain ⟨B,f,x,y,t⟩ := next
  have g := x.mul (((slow (Space.need D b)).mul (pl.density.add (Slow.const 1))).add (Slow.const 1))
  refine ⟨B,_,g,fun h => Nat.succ_le_of_lt (Nat.mul_pos (y h) (Nat.succ_pos _)),?_⟩
  intro q S e p
  obtain ⟨z,tests,d⟩ := plan q S p
  subst q
  obtain ⟨r,inj,l⟩ := Orders.spatial S.rank_size pk s tests
  have sm := S.size.trans (levels_large _).le
  refine Divided.stage (y _) (layer (valid _ _) sm l) (occupied (r ∘ z) ?_)
  intro i hi
  apply (at_rep (t _) (S:=S.piece z i) rfl (d i hi)).sub
  intro j hj
  obtain ⟨m,h⟩ := mem_fiber.mp hj
  letI : DecidableEq E := Classical.typeDecidableEq _
  exact mem_fiber.mpr ⟨m,inj (mem_image_of_mem _ m) (mem_image_of_mem _ hi) h⟩

theorem spatial (next : Feasible a Q) (pk : 0 < K) (b : ℕ) (pl : Slow l)
    (plan : ∀ q S, P q S → ∃ z : Finset S.label → R3,
      (∀ i ∈ S.M, ∀ w : Annuli b K,
        Sparse univ (w.record (occurrences S.M) z i) q (l (levels S.n))) ∧
      ∀ i ∈ S.M, Represents (Q q) (S.piece z i)) : Feasible a P :=
  spatial_in R3 next pk b pl plan

end Feasible

end
end Voronoi.Short
