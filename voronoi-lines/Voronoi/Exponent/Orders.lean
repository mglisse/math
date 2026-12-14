import Voronoi.Exponent.AwayOrder

/-!
# Assembly of the two orders

The terminal diameter proof, the terminal height proof and the
mixed graph test are independent inputs. Their constants can be
chosen before the final restriction to sufficiently small d/r.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q D : ℕ} {C H γ c : ℝ}

theorem Along.split (yes : Solved (ByAxis C H c) q (E:=E))
    (no : Solved (OffAxis C H c) q (E:=E)) : Solved (Along C H) q (E:=E) := by
  refine yes.dichotomy no ?_
  rintro S ⟨sm,N,a⟩
  let f := fun i => decide (‖S.W N i‖ ≤ c*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl ⟨sm.sub sub,N,a.sub sub,fun _ hj => of_decide_eq_true ((eq _ hj).trans z)⟩
  · refine .inr ⟨sm.sub sub,N,a.sub sub,?_⟩
    intro j hj
    exact (lt_of_not_ge (fun e => z ((eq _ hj).symm.trans (decide_eq_true e)))).le

def UniformDiameter (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℕ) :=
  ∀ C : ℝ, 201 ≤ C → ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → Solved (DiameterBand C H) q (E:=E)

def UniformHeight (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℕ) :=
  ∀ C : ℝ, 201 ≤ C → ∃ c γ H₀ : ℝ, 0 < c ∧ c ≤ 1/100 ∧ 0 < γ ∧ 100*20100*γ ≤ 1 ∧
    ∀ H, H₀ ≤ H → Solved (HeightBand C H c γ) q (E:=E)

def UniformMixed (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℕ) :=
  ∀ C c η : ℝ, 201 ≤ C → 0 < c → c ≤ 1/100 → 0 < η → η ≤ 1/4 →
    Nonempty (MixedTest E q C c η)

theorem orders [ProperSpace E] (f : Frame E) (components : LiftedSlice.Uniform E q D)
    (p : Polar.Test E q) (diam : UniformDiameter E q)
    (ht : UniformHeight E q) (mix : UniformMixed E q) :
    ∀ C : ℝ, 201 ≤ C → ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → Solved (Along C H) q (E:=E) := by
  intro C big
  obtain ⟨L,one⟩ := diam C big
  obtain ⟨c,γ,M,pc,tiny,pos,cut,two⟩ := ht C big
  refine ⟨max (max L M) (max (2*C) (2*C/p.δ)),?_⟩
  intro H h
  obtain ⟨⟨a,b⟩,large,cap⟩ := (show (L ≤ H ∧ M ≤ H) ∧ (2*C ≤ H ∧ 2*C/p.δ ≤ H) by
    simpa only [max_le_iff] using h)
  have hcap := (div_le_iff₀' p.pos).mp cap
  exact Along.split
    (ByAxis.solve f components p big large hcap tiny pos cut (one _ a) (two _ b))
    (OffAxis.solve f components p big large hcap pc
      (fun η => mix C c η big pc tiny) (one _ a))

theorem tests_of_terminal [ProperSpace E] (f : Frame E)
    (components : ∀ q : ℕ, 0 < q → ∃ N, LiftedSlice.Uniform E q N)
    (angular : ∀ q : ℕ, 0 < q → Nonempty (Angular.Decomposition E q))
    (bounded : ∀ q : ℕ, 0 < q → ∀ H : ℝ, 1 ≤ H → Solved (BoundedBand H) q (E:=E))
    (diam : ∀ q : ℕ, 0 < q → UniformDiameter E q)
    (ht : ∀ q : ℕ, 0 < q → UniformHeight E q)
    (mix : ∀ q : ℕ, 0 < q → UniformMixed E q) : Tests E := by
  have p (q : ℕ) (pq : 0 < q) := Polar.test f (angular q pq).some
  refine tests_of_localized f components p bounded ?_
  intro q pq
  obtain ⟨D,s⟩ := components q pq
  exact orders f s (p q pq).some (diam q pq) (ht q pq) (mix q pq)

end Voronoi.Exponent.Nearest
