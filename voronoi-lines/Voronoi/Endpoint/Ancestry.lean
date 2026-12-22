import Voronoi.Endpoint.Fork

/-!
# Joining two occurrences and two split nodes
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

namespace Fork

variable {u v w z : Fork g A}

theorem merge (m : i ∈ A e) (l : j ∈ A e)
    (q : g.joint e i j = t) (h : 0 < t) :
    ∃ v : Fork g A, v.edge = e ∧ v.level = t ∧
      g.duo e t i = g.duo e t v.key ∧ g.duo e t j = g.duo e t v.key := by
  let V := (A e).filter fun z => g.duo e t z = g.duo e t i
  have ne : V.Nonempty := ⟨i,mem_filter.mpr ⟨m,rfl⟩⟩
  let v := V.min' ne
  obtain ⟨mv,c⟩ := mem_filter.mp (min'_mem V ne)
  have f : g.duo e t j = g.duo e t v := (g.joint_le.mp q.le).symm.trans c.symm
  have b : ∃ z ∈ A e, g.joint e v z = t := by
    by_cases x : g.joint e v i = t
    · exact ⟨i,m,x⟩
    refine ⟨j,l,le_antisymm (g.joint_le.mpr f.symm) ?_⟩
    by_contra! p
    have r : g.joint e v i ≤ t-1 := by have : g.joint e v i ≤ t := g.joint_le.mpr c; omega
    have s : g.joint e v j ≤ t-1 := by omega
    have := g.joint_le.mpr ((g.joint_le.mp r).symm.trans (g.joint_le.mp s))
    omega
  have low : ∀ z ∈ A e, g.duo e t z = g.duo e t v → v ≤ z :=
    fun z a t => min'_le _ z (mem_filter.mpr ⟨a,t.trans c⟩)
  exact ⟨⟨e,t,v,mv,low,h,b⟩,rfl,rfl,c.symm,f⟩

theorem ancestor (a : u.level ≤ t) (b : v.level ≤ t)
    (same : place t u = place t v) :
    ∃ w, u ≤ w ∧ v ≤ w ∧ w.level ≤ t := by
  obtain ⟨e,h⟩ := Prod.mk.inj same
  rw [e] at h
  let s := g.joint v.edge u.key v.key
  have m : s ≤ t := g.joint_le.mpr h
  by_cases r : s ≤ max u.level v.level
  · rcases le_total u.level v.level with l|l
    · rw [max_eq_right l] at r
      exact ⟨v,⟨l,by rw [place,place,e,g.joint_le.mp r]⟩,le_rfl,b⟩
    · rw [max_eq_left l] at r
      exact ⟨u,le_rfl,⟨l,by rw [place,place,e,g.joint_le.mp r]⟩,a⟩
  obtain ⟨w,ew,lw,x,y⟩ := merge (e ▸ u.chosen) v.chosen (g := g)
    (t := s) rfl (by omega)
  refine ⟨w,⟨by omega,?_⟩,⟨by omega,?_⟩,by omega⟩
  · rw [place,place,e,ew,lw,x]
  · rw [place,place,ew,lw,y]

theorem common (e : u.edge = v.edge) : ∃ w, u ≤ w ∧ v ≤ w := by
  let t := max (max u.level v.level) (g.joint v.edge u.key v.key)
  have h : g.duo v.edge t u.key = g.duo v.edge t v.key := g.joint_le.mp (le_max_right ..)
  obtain ⟨w,a,b,_⟩ := ancestor (t := t) (u := u) (v := v) (by unfold t; omega)
    (by unfold t; omega) (by rw [place,place,e,h])
  exact ⟨w,a,b⟩

theorem children (a : u ⋖ w) (b : v ⋖ w)
    (e : place (w.level-1) u = place (w.level-1) v) : u = v := by
  have x := strict a.lt
  have y := strict b.lt
  obtain ⟨z,l,r,t⟩ := ancestor (by omega) (by omega) e
  have s := ascend a.lt.le l (by omega)
  have n : z ≠ w := fun p => (show z.level ≠ w.level by omega) (congrArg level p)
  exact ((a.eq_or_eq l s).resolve_right n).symm.trans ((b.eq_or_eq r s).resolve_right n)

end Fork

end
end Voronoi.Endpoint
