import Voronoi.Fan.Survivors

/-!
# Approaching the tie along a strict pair feature
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α]

theorem Edge.pair_curve (h : Edge L T x j k v) (q : Exact L T x)
    (mi : i ∈ T) (ij : i ≠ j) (ik : i ≠ k) :
    ∃ Y : ℝ → R3, Y 0 = x ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      ContinuousAt Y s ∧ (s < 0 → Exact L {j,k} (Y s)) := by
  obtain ⟨e,sl⟩ := h.slice
  let o := arrange h.ne ij ik
  obtain ⟨c,ce⟩ := o.chart_with (h.triple q.tied mi ij ik) (h.regular sl mi ij ik)
  let Y (s : ℝ) := c.solve L (0,s,0)
  let f (s : ℝ) := (L,((0,s,0) : Z))
  have cf : Continuous f := by unfold f; fun_prop
  have g : ∀ᶠ s in 𝓝 (0:ℝ), o.box e x L (Y s) = (0,s,0) ∧ ContinuousAt Y s := by
    filter_upwards [(cf.continuousAt (x:=0)).eventually c.right] with s d
    have z := d.1
    rw [ce] at z
    exact ⟨z,d.2.comp (f:=f) (x:=s) cf.continuousAt⟩
  have yc : Tendsto Y (𝓝 0) (𝓝 x) := by
    have a := g.self_of_nhds.2.tendsto
    rw [show Y 0 = x from c.base] at a
    exact a
  have wins : ∀ᶠ s in 𝓝 (0:ℝ), ∀ l ∈ T, l ≠ j → l ≠ k → s < 0 →
      (L l).score (Y s) < (L j).score (Y s) := by
    refine T.eventually_all.mpr fun l ml => ?_
    by_cases lj : l = j
    · exact Eventually.of_forall fun _ f => (f lj).elim
    by_cases lk : l = k
    · exact Eventually.of_forall fun _ _ f => (f lk).elim
    have cmp := sl.compare (i:=i) (l:=l) (h.exposes i mi ij ik) (h.exposes l ml lj lk)
    filter_upwards [g,(yc.prodMk_nhds (tendsto_const_nhds (x:=x))).eventually cmp] with s hs d _ _ neg
    have a : gap L k j (Y s) = 0 := congrArg Prod.fst hs.1
    have b : gap L i j (Y s) = s := congrArg (fun z : Z => z.2.1) hs.1
    have u : inner ℝ e (Y s - x) = 0 := congrArg (fun z : Z => z.2.2) hs.1
    have z (l) (m : l ∈ T) : gap L l j x = 0 := sub_eq_zero.mpr (q.tie m h.left)
    have ne : Y s ≠ x := fun d => neg.ne (b.symm.trans ((congrArg _ d).trans (z i mi)))
    have mon : 0 < (gap L i j (Y s) - gap L i j x) * (gap L l j (Y s) - gap L l j x) :=
      d ne (a.trans (z _ h.right).symm) (by simp only [u,sub_self,inner_zero_right])
    rw [b,z i mi,z l ml,sub_zero,sub_zero] at mon
    exact sub_neg.mp (neg_of_mul_pos_right mon neg.le)
  refine ⟨Y,c.base,?_⟩
  filter_upwards [g,wins,yc.eventually (outside_near q)] with s hs w a
  refine ⟨hs.2,fun b => ?_⟩
  have eq : gap L k j (Y s) = 0 := congrArg Prod.fst hs.1
  have t := (tie_two (i:=j) (j:=k) (L:=L) (x:=Y s)).mpr (sub_eq_zero.mp eq)
  refine Exact.of_ties (insert_nonempty _ _) t ?_
  intro l ml d md
  rw [t _ ml j (by simp)]
  by_cases u : d ∈ T
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at md
    exact w d u md.1 md.2 b
  · exact a j h.left d u

end
end Voronoi.Fan
