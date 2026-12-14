import Voronoi.Fan.Secants

/-!
# Successful triples on a fixed edge follow one common germ
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

theorem Edge.alone (h : Edge L T x j k v) : Alone L T x j ∧ Alone L T x k := by
  constructor
  · intro l m jl d
    by_cases lk : l = k
    · exact h.diff (lk ▸ d.symm)
    have f := h.exposes l m jl.symm lk
    rw [← d,sub_self,inner_zero_left] at f
    exact (lt_irrefl _ f)
  · intro l m kl d
    by_cases lj : l = j
    · exact h.diff (lj ▸ d)
    have f := h.exposes l m lj kl.symm
    rw [← d,h.tangent] at f
    exact lt_irrefl _ f

theorem Edge.triple (h : Edge L T x j k v) (q : x ∈ ties L T) (mi : i ∈ T)
    (ij : i ≠ j) (ik : i ≠ k) : Triple L {j,k,i} x :=
  triple_of_pair q h.left h.right mi h.ne.symm ij.symm ik.symm h.alone.1 h.alone.2

def Survives (L : α → Site R3) (U : Finset α) (x : R3) :=
  ∀ᶠ y in 𝓝 x, y ∈ ties L U → Weak L U y

def active (L : α → Site R3) (T : Finset α) (x : R3) (j k : α) : Finset α :=
  T.filter fun i => i ≠ j ∧ i ≠ k ∧ Survives L {j,k,i} x

theorem active_sub : active L T x j k ⊆ T := filter_subset _ _

variable [Fintype α]

theorem Edge.meet (h : Edge L T x j k v) (q : x ∈ ties L T)
    (a : i ∈ active L T x j k) (b : l ∈ active L T x j k) :
    ∀ᶠ y in 𝓝 x, y ∈ ties L {j,k,i} → (L l).score y = (L j).score y := by
  obtain ⟨e,sl⟩ := h.slice
  obtain ⟨mi,ij,ik,fi⟩ := mem_filter.mp a
  obtain ⟨ml,lj,lk,fl⟩ := mem_filter.mp b
  let o := arrange h.ne lj lk
  obtain ⟨c,ce⟩ := o.chart_with (h.triple q ml lj lk) (h.regular sl ml lj lk)
  let Y (y : R3) := c.solve L (0,0,inner ℝ e (y-x))
  have p : Tendsto (fun y : R3 => (L,((0,0,inner ℝ e (y-x)) : Z))) (𝓝 x) (𝓝 (L,0)) := by
    have d : Continuous (fun y : R3 => (L,((0,0,inner ℝ e (y-x)) : Z))) := by fun_prop
    simpa only [sub_self,inner_zero_right] using (d.continuousAt (x:=x)).tendsto
  have yc : Tendsto Y (𝓝 x) (𝓝 x) := by
    have u := c.right.self_of_nhds.2.tendsto.comp p
    rw [c.base] at u
    exact u
  have cmp := sl.compare (i:=i) (l:=l) (h.exposes i mi ij ik) (h.exposes l ml lj lk)
  filter_upwards [fi,yc.eventually fl,p.eventually c.right,
    (tendsto_id.prodMk_nhds yc).eventually cmp] with y bi bl r same ty
  have eq : o.box e x L (Y y) = (0,0,inner ℝ e (y-x)) := by
    have g := r.1
    rw [ce] at g
    exact g
  have tl := o.of_box eq
  have g : Y y = y := by
    by_contra ne
    have eps : inner ℝ e (y-x) = inner ℝ e (Y y-x) :=
      (congrArg (fun z : Z => z.2.2) eq).symm
    have d : gap L k j y = gap L k j (Y y) := by
      unfold gap
      rw [ty k (by simp) j (by simp),tl k (by simp) j (by simp),sub_self,sub_self]
    have m : gap L i j (Y y) ≤ 0 := sub_nonpos.mpr (bl tl j (by simp) i)
    have n : gap L l j y ≤ 0 := sub_nonpos.mpr (bi ty j (by simp) l)
    have ui : gap L i j y = 0 := sub_eq_zero.mpr (ty _ (by simp) _ (by simp))
    have ul : gap L l j (Y y) = 0 := sub_eq_zero.mpr (tl _ (by simp) _ (by simp))
    exact (same (Ne.symm ne) d eps).not_ge (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (m.trans_eq ui.symm)) (sub_nonpos.mpr (n.trans_eq ul.symm)))
  rw [← g]
  exact tl _ (by simp) _ (by simp)

theorem Edge.together (h : Edge L T x j k v) (q : x ∈ ties L T)
    (a : i ∈ active L T x j k) :
    ∃ P ⊆ T, active L T x j k ⊆ P ∧ Continues L P x ∧
      ∀ᶠ y in 𝓝 x, y ∈ ties L {j,k,i} → Weak L P y := by
  let A := active L T x j k
  let P := insert j (insert k A)
  obtain ⟨mi,ij,ik,fi⟩ := mem_filter.mp a
  have joint : ∀ᶠ y in 𝓝 x, y ∈ ties L {j,k,i} → Weak L P y := by
    filter_upwards [fi,A.eventually_all.mpr (fun l m => h.meet q a m)] with y u r g
    intro l ml d
    rcases mem_insert.mp ml with rfl|b
    · exact u g _ (by simp) d
    rcases mem_insert.mp b with rfl|b
    · exact u g _ (by simp) d
    rw [r l b g]
    exact u g _ (by simp) d
  refine ⟨P,insert_subset h.left (insert_subset h.right active_sub),
    fun _ m => mem_insert_of_mem (mem_insert_of_mem m),⟨{j,k,i},?_,h.triple q mi ij ik,?_⟩,joint⟩
  · exact triple_sub (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      (mem_insert_of_mem (mem_insert_of_mem a))
  · exact joint.mono fun _ b w => (b w).tied

end
end Voronoi.Fan
