import Voronoi.Road.Outer
import Voronoi.Travel.Count

/-!
# A spatial test whose length can grow with the size of the sample
-/

namespace Voronoi.Span

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Tier
attribute [local instance] Exposure.geometry

theorem layer_cost (b : Rate μ 1 x) (t : Rate μ 2 f) (s : Rate μ 2 g) :
    Rate μ 2 (fun h => f h * (Short.price (x h) h * (g h+1) + 1)) :=
  t.mul (((Tier.price b .var).mul (s.add (.const 1))).add (.const 1))

theorem spatial (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {a : ℕ} {P Q : ℕ → Sample R3 χ → Prop} (next : Feasible a Q (Rate μ 2))
    (pk : 0 < K) (l : Rate μ 0 x) (pl : Rate μ 2 g)
    (plan : ∀ q S, q = levels S.n → P q S → ∃ z : Finset S.label → E,
      (∀ i ∈ S.M, ∀ w : Annuli (x q) K,
        Sparse univ (w.record (occurrences S.M) z i) q (g q)) ∧
      ∀ i ∈ S.M, Represents (Q q) (S.piece z i)) : Feasible a P (Rate μ 2) := by
  obtain ⟨D,s⟩ := Spatial.packing E (8*K+2)
  obtain ⟨B,f,p₀,y,t⟩ := next
  have g := layer_cost (Rates.space (.const D) l) p₀ pl.density
  refine ⟨B,_,g,fun h => Nat.succ_le_of_lt (Nat.mul_pos (y h) (Nat.succ_pos _)),?_⟩
  intro q S e p
  obtain ⟨z,tests,d⟩ := plan q S e p
  subst q
  obtain ⟨r,inj,l⟩ := Orders.spatial S.rank_size pk s tests
  have sm := S.size.trans (levels_large _).le
  refine Divided.stage (y _) (layer (valid _ _) sm l) (occupied (r ∘ z) ?_)
  intro i hi
  apply (Feasible.at_rep (t _) (S:=S.piece z i) rfl (d i hi)).sub
  intro j hj
  obtain ⟨m,h⟩ := mem_fiber.mp hj
  letI : DecidableEq E := Classical.typeDecidableEq _
  exact mem_fiber.mpr ⟨m,inj (mem_image_of_mem _ m) (mem_image_of_mem _ hi) h⟩

end
end Voronoi.Span
