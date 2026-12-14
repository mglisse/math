import Voronoi.Fan.Approach
import Voronoi.Fan.Loss

/-!
# Moving a single pivot line
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

def one (i : α) (w : R3) (a : α) : R3 := if a = i then w else 0

@[simp] theorem one_self : one i w i = w := by simp [one]

theorem fixed (ne : j ≠ i) : travel L (one i w) t j = L j :=
  travel_fixed _ (by simp [one,ne]) _

theorem triple_win (win : Exact L {j,k} x) (ij : i ≠ j) (ik : i ≠ k)
    (tie : Arbitrary.diff (travel L (one i w) t) i j x = 0) : Exact (travel L (one i w) t) {j,k,i} x := by
  let B := travel L (one i w) t
  have g : (B i).score x = (B j).score x := by
    change Arbitrary.diff B i j x = 0 at tie
    simp only [Arbitrary.diff,Site.sqDist,Site.distance] at tie
    linarith only [tie]
  have b : (B k).score x = (B j).score x := by
    unfold B
    rw [fixed ik.symm,fixed ij.symm]
    exact win.tie (by simp) (by simp)
  have f (a) (ha : a ∈ ({j,k,i} : Finset α)) : (B a).score x = (B j).score x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> first | rfl | assumption
  refine Exact.of_ties (insert_nonempty _ _) (fun a ha c hc => (f a ha).trans (f c hc).symm) ?_
  intro a ha d hd
  change (B d).score x < (B a).score x
  rw [f a ha]
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hd
  unfold B
  rw [fixed hd.2.2,fixed ij.symm]
  exact win.strict (by simp) (by simp [hd.1,hd.2.1])

theorem nudge (win : Exact L T x) (mi : i ∈ T) (mj : j ∈ T) (ij : i ≠ j)
    (pos : 0 < inner ℝ ((L i).residual x) w) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Arbitrary.diff (travel L (one i w) t) i j x < 0 := by
  have z : Arbitrary.diff L i j x = 0 := sub_eq_zero.mpr (tied_sq_iff.mp win.tied _ mi _ mj)
  have r := force_product (f:=fun _ => 1) (w:=one i w) continuousAt_const z
    (by simp [one,ij.symm]) (by simpa using pos)
  simpa only [mul_one] using r

variable [Fintype α] {W : Set R3}

theorem Edge.pivot (h : Edge L T x j k v) (q : Exact L T x)
    (mi : i ∈ T) (ij : i ≠ j) (ik : i ≠ k) (pos : 0 < inner ℝ ((L i).residual x) w)
    (fail : ¬ Survives L {j,k,i} x) (hw : W ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (travel L (one i w) t), Contact B {j,k,i} W := by
  obtain ⟨Y,y0,g⟩ := h.pair_curve q mi ij ik
  obtain ⟨A,u,D,b,e⟩ := mem_nhds_prod_iff.mp (loss (h.triple q.tied mi ij ik) fail hw)
  have c := g.self_of_nhds.1.tendsto
  rw [y0] at c
  obtain ⟨r,p,f⟩ := interval_near (g.and (c.eventually (eventually_mem_set.mpr b)))
  have st : -r ∈ Set.Icc (-r) r := ⟨le_rfl,by linarith⟩
  have near := f _ st
  have pair := near.1.2 (neg_neg_of_pos p)
  have l := pair.strict (x:=j) (y:=i) (by simp) (by simp [ij,ik])
  have d : 0 < Arbitrary.diff L i j (Y (-r)) := by
    simp only [Arbitrary.diff,Site.sqDist,Site.distance]
    linarith only [l]
  have a := travel_near L (one i w)
  have o : Tendsto (fun t => (travel L (one i w) t,Y (-r))) (𝓝[>] 0) (𝓝 (L,Y (-r))) :=
    a.prodMk_nhds tendsto_const_nhds
  filter_upwards [nudge q mi h.left ij pos,a.eventually (eventually_mem_set.mpr u),
    ((diff_cont i j).continuousAt.tendsto.comp o).eventually_const_lt d] with t neg inA start
  let B := travel L (one i w) t
  have con : ContinuousOn (fun s => Arbitrary.diff B i j (Y s)) (Set.Icc (-r) 0) := by
    intro s m
    exact ((diff_cont i j).continuousAt.comp (f:=fun t => (B,Y t)) (x:=s)
      (continuousAt_const.prodMk_nhds (f s ⟨m.1,m.2.trans p.le⟩).1.1)).continuousWithinAt
  have nh : Arbitrary.diff B i j (Y 0) < 0 := by rw [y0]; exact neg
  obtain ⟨s,m,val⟩ := intermediate_value_Ioo' (neg_neg_of_pos p).le con ⟨nh,start⟩
  have step := f s ⟨m.1.le,m.2.le.trans p.le⟩
  exact e (show (B,Y s) ∈ A ×ˢ D from ⟨inA,step.2⟩)
    (triple_win (step.1.2 m.2) ij ik val)

end
end Voronoi.Fan
