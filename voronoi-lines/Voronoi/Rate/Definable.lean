import Voronoi.Rate.Failure

/-!
# Uniformity of the first failure relation and its compact selection
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent

variable {β : Type} {G : Type 1} {b : G → ℕ} {D : Tower W}
variable {P : G → ℝ → R3 → Prop} {O : G → β → R3 → R3} {δ : G → ℝ}
variable {X Y : G → W → R3} {t u : G → W → ℝ} {K p : ℝ}

namespace Tower.uniform

theorem some_real {F : G → W → ℝ → Prop}
    (p : D.next.uniform b (fun a w => F a w.1 w.2)) :
    D.uniform b (fun a w => ∃ x, F a w x) := p.exists_real

theorem all_real {F : G → W → ℝ → Prop}
    (p : D.next.uniform b (fun a w => F a w.1 w.2)) :
    D.uniform b (fun a w => ∀ x, F a w x) := p.forall_real

theorem all_space {F : G → W → R3 → Prop}
    (p : D.next.next.next.uniform b (fun a w => F a w.1.1.1 (point w.1.1.2 w.1.2 w.2))) :
    D.uniform b (fun a w => ∀ x, F a w x) := by
  simpa only [not_exists,not_not] using
    (exists_space (D:=D) (P:=fun a w x => ¬ F a w x) p.not).not

end Tower.uniform

namespace Forward

def Family (b : G → ℕ) (P : G → ℝ → R3 → Prop) :=
  ∀ ⦃W : Type⦄ [TopologicalSpace W] (D : Tower W)
    {t : G → W → ℝ} {X : G → W → R3},
    (D.ctx G).scalar t → (D.ctx G).vector X →
    D.uniform b (fun a w => P a (t a w) (X a w))

def Outputs (O : G → β → R3 → R3) :=
  ∀ ⦃W : Type⦄ [TopologicalSpace W] (D : Tower W)
    {X : G → W → R3}, (D.ctx G).vector X →
    ∀ i, (D.ctx G).vector (fun a w => O a i (X a w))

theorem Family.adhere (h : Family b P) :
    Family b (fun a t X => X ∈ closure {Y | P a t Y}) := by
  intro W _ D s Z st x
  simp only [Metric.mem_closure_iff,Set.mem_setOf,dist_eq_norm]
  apply Tower.uniform.all_real
  refine (D.next.basic b (D.ctx G).last.pos).imp ?_
  apply Tower.uniform.exists_space
  have y := (D.ctx G).next.last_space
  refine (h D.next.next.next.next st.lift.lift.lift.lift y).and ?_
  have n := (x.lift.lift.lift.lift.sub y).le_norm (D.ctx G).last.lift.lift.lift
  simpa only [not_le] using (D.next.next.next.next.basic b n).not

theorem Family.first (h : Family b P) :
    Family b (fun a t => First {X | P a t X}) := by
  intro W _ D s Z st x
  unfold First
  simp only [Set.mem_setOf]
  refine (h D st x).and ?_
  apply Tower.uniform.all_space
  have y := (D.ctx G).last_space
  exact (h D.next.next.next st.lift.lift.lift y).imp
    (D.next.next.next.basic _ (before_formula (D:=D.next.next.next) x.lift.lift.lift y))

variable [Fintype β]

theorem Outputs.near (o : Outputs O) (x : (D.ctx G).vector X) (y : (D.ctx G).vector Y) :
    (D.ctx G).formula (fun a w => Near (O a) (δ a) (X a w) (Y a w)) :=
  formula.all fun i => ((o D x i).sub (o D y i)).norm_le ((D.ctx G).scalar_const δ)

theorem Family.bad (h : Family b P) (o : Outputs O) (δ : G → ℝ)
    (st : (D.ctx G).scalar t) (su : (D.ctx G).scalar u) (x : (D.ctx G).vector X) :
    D.uniform b (fun a w => Bad (P a) (O a) (δ a) (t a w) (u a w) (X a w)) := by
  refine (D.basic _ (st.le su)).and ((h D st x).and (Tower.uniform.not ?_))
  apply Tower.uniform.exists_space
  have y := (D.ctx G).last_space
  exact (h D.next.next.next su.lift.lift.lift y).and
    (D.next.next.next.basic _ (o.near (D:=D.next.next.next) x.lift.lift.lift y))

theorem Family.early (h : Family b P) (o : Outputs O) (δ : G → ℝ) :
    Family b (fun a => Early (P a) (O a) (δ a)) := by
  intro W _ D t X st x
  unfold Early
  apply Tower.uniform.some_real
  have u := (D.ctx G).last
  refine (h.bad o δ (D:=D.next) st.lift u x.lift).and ?_
  apply Tower.uniform.all_real
  have v := (D.ctx G).next.last
  refine Tower.uniform.imp ?_ (D.next.next.basic _ (u.lift.le
    (((D.ctx G).next.next.scalar_real 2).mul v)))
  apply Tower.uniform.exists_space
  exact h.bad o δ (D:=D.next.next.next.next.next)
    st.lift.lift.lift.lift.lift v.lift.lift.lift (D.ctx G).next.next.last_space

theorem Family.pick (h : Family b P) (o : Outputs O) (δ : G → ℝ) :
    Family b (fun a => Pick (P a) (O a) (δ a)) :=
  (h.early o δ).adhere.first

end Forward


end Voronoi.Rate
