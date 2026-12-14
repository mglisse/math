import Voronoi.AngularScale.Layers
import Voronoi.AngularScale.Observations

/-!
# Orienting each edge by its own offsets suffices
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular Polar
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m b q u : ℕ} {S : Sample E} {F : S.label → S.label → Prop}
variable {r s : Fin (S.k+2)} {a c : Fin b → ℝ} {N : E}

theorem coded [Nonempty S.label] (p : Parameters E 1) (sc : Scale p.ε p.K)
    (I : Intervals p a c) (roles : RoleGraph S F r s)
    (off : ∀ ⦃x y⦄, F x y → ‖(S.L x).p‖ ≤ ‖(S.L y).p‖)
    (unit : ‖N‖ = 1) (w : ∀ ⦃x y⦄, F x y → Across S N p.δ a c x y)
    (g : Fin m → Frame E) (h : E → Fin m)
    (near : ∀ T, ‖T‖ = 1 → inner ℝ N T = 0 →
      (g (h T)).N = N ∧ ‖T-(g (h T)).T‖ < p.δ)
    (many : Fintype.card (Fin m × Bool) * layers p.d.count < b) :
    Sparse univ F q (enough m b * cost (layers p.d.count)) := by
  refine Sparse.steps (Code S p g a c) many (codes_exist p unit w g h near) ?_
  intro u t
  let H := fun x y => F x y ∧ ∀ k, Code S p g a c u (t k) x y
  have rg : RoleGraph S H r s := roles.sub fun _ _ e => e.1
  let L := orient (g u.1) u.2 ∘ S.L
  have exact' (i) : (S.L i).Same (L i) := same (g u.1) u.2 (S.L i)
  have run := observations p I rg exact' (fun i => forward (g u.1) u.2 (S.L i))
    (t 0) (Count.tail t) (first_tail t) (fun _ _ e => (e.2 0).1)
    (fun k _ _ e => (e.2 k.succ).1) (fun k _ _ e => (e.2 k.succ).2)
  refine on_layers run sc le_rfl (left:=fun i => S.color i = r)
    (fun _ _ e => ⟨(rg.color e).1,fun v => rg.diff (v.symm.trans (rg.color e).2)⟩) ?_
  intro i j e
  rw [(exact' i).1,(exact' j).1]
  exact off e.1

theorem orient_edges {χ : Option ℕ} {S : Sample E χ} {F : S.label → S.label → Prop}
    {D : S.label → Site E} (diff : ∀ ⦃x y⦄, F x y → S.color x ≠ S.color y)
    (test : ∀ (T : S.label → S.label → Prop) (r s : Fin (S.k+2)), RoleGraph S T r s →
      (∀ ⦃x y⦄, T x y → either F x y) →
      (∀ ⦃x y⦄, T x y → ‖(D x).p‖ ≤ ‖(D y).p‖) → Sparse univ T q m) :
    Sparse univ F q (16*m) := by
  let A (x y) := either F x y ∧ ‖(D x).p‖ ≤ ‖(D y).p‖
  have not_eq ⦃x y⦄ (e : A x y) : S.color x ≠ S.color y :=
    e.1.elim (fun h => diff h) (fun h => (diff h).symm)
  have p : Sparse univ A q (16*m) := by
    refine Sample.by_roles not_eq ?_
    intro r s ne
    exact test (S.RolesAt r s A) r s ⟨ne,fun _ _ e => ⟨e.1,e.2.1⟩⟩
      (fun _ _ e => e.2.2.1) (fun _ _ e => e.2.2.2)
  refine p.reorder ?_
  intro x y g
  exact (le_total _ _).imp (fun d => ⟨.inl g,d⟩) (fun d => ⟨.inr g,d⟩)

end
end Voronoi.AngularScale
