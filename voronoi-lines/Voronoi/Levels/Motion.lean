import Voronoi.Levels.Isolation

/-!
# Changing the height or the transverse coordinate on a smooth bisector
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {f g : R3 → ℝ} {u w : R3} {P : Finset R3}

def Motion (o : R3) (g : R3 → ℝ) (W : Set R3) (y : R3) :=
  ∀ V ∈ 𝓝 y,
    (∃ z ∈ V, z ∈ W ∧ H o z < H o y) ∧
    (∃ z ∈ V, z ∈ W ∧ H o z = H o y ∧ g z < g y) ∧
    (∃ z ∈ V, z ∈ W ∧ H o z = H o y ∧ g y < g z)

theorem Box.motion (c : Box o x f g) :
    ∀ᶠ y in 𝓝 x, Motion o g {z | f z = f y} y := by
  filter_upwards [c.left,c.cont.continuousAt.eventually c.right.eventually_nhds]
    with y e a V m
  have b := a.self_of_nhds.2.tendsto
  rw [e] at b
  have r := a.and (b.eventually (eventually_mem_set.mpr m))
  let F (t : ℝ) : Z := (f y,t,g y)
  let G (t : ℝ) : Z := (f y,H o y,t)
  have f₁ : Tendsto F (𝓝 (H o y)) (𝓝 (chart o f g y)) :=
    (show Continuous F by unfold F; fun_prop).continuousAt
  have g₁ : Tendsto G (𝓝 (g y)) (𝓝 (chart o f g y)) :=
    (show Continuous G by unfold G; fun_prop).continuousAt
  obtain ⟨s,⟨⟨u,_⟩,v⟩,l⟩ := (((f₁.eventually r).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=H o y) (s:=Set.Iio (H o y)))).exists
  obtain ⟨t,⟨⟨p,_⟩,q⟩,l₁⟩ := (((g₁.eventually r).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=g y) (s:=Set.Iio (g y)))).exists
  obtain ⟨w,⟨⟨d,_⟩,h⟩,l₂⟩ := (((g₁.eventually r).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=g y) (s:=Set.Ioi (g y)))).exists
  simp only [chart,F,G,Prod.mk.injEq] at u p d
  exact ⟨⟨_,v,u.1,u.2.1.trans_lt l⟩,⟨_,q,p.1,p.2.1,p.2.2.trans_lt l₁⟩,
    ⟨_,h,d.1,d.2.1,lt_of_lt_of_eq l₂ d.2.2.symm⟩⟩

theorem pair_motion (h : Ready L o x) (t : x ∈ ties L T) (s : Rich L T x)
    (n : S.card = 2) (m : S ⊆ T) (d : ¬ Common L S x) :
    ∃ g : R3 → ℝ, Continuous g ∧
      ∀ᶠ y in 𝓝 x, y ∈ ties L S → Motion o g (ties L S) y := by
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp n
  have a : i ∈ ({i,j} : Finset α) := by simp
  have b : j ∈ ({i,j} : Finset α) := by simp
  have l : ¬ singles L T x ⊆ ({i,j} : Finset α) :=
    fun e => (by omega : ¬ 3 ≤ 2) (s.1.trans ((Finset.card_le_card e).trans n.le))
  obtain ⟨k,c,u⟩ := Finset.not_subset.mp l
  have ik : i ≠ k := fun e => u (e ▸ a)
  have jk : j ≠ k := fun e => u (e ▸ b)
  have z : (L i).foot x ≠ (L j).foot x := by
    intro e
    apply d
    intro r hr s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr hs
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> first | rfl | exact e | exact e.symm
  have q : Triple L {i,j,k} x := by
    refine ⟨triple_card ne ik jk,sub_ties t (triple_sub (m a) (m b) (singles_sub c)),?_⟩
    have r := (mem_filter.mp c).2 _ (m a) ik.symm
    have v := (mem_filter.mp c).2 _ (m b) jk.symm
    intro u hu w hw f
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hw
    rcases hu with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;>
      first | exact (f rfl).elim | exact z | exact z.symm | exact r | exact v |
        exact r.symm | exact v.symm
  obtain ⟨w⟩ := h.triple_box q ⟨i,j,k,ne,ik,jk,rfl⟩
  refine ⟨gap L i k,(gap_grad L x _ _).cont,?_⟩
  filter_upwards [w.motion] with y p e
  have f : {z | gap L i j z = gap L i j y} = ties L {i,j} := by
    ext z
    simp only [Set.mem_setOf_eq,gap,tie_two.mp e,sub_self,sub_eq_zero,tie_two]
    exact eq_comm
  rw [← f]
  exact p

end Voronoi.Levels
