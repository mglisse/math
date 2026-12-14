import Voronoi.Arbitrary.Rays

/-!
# Paths on the unit sphere with disjointness for independent incidences
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

open Frame
open scoped unitInterval

theorem second_label (h : 2 ≤ T.card) (a : i ∈ T) : ∃ j ∈ T, i ≠ j := by
  have g := card_erase_of_mem a
  obtain ⟨j,m⟩ := card_pos.mp (show 0 < (T.erase i).card by omega)
  exact ⟨j,(mem_erase.mp m).2,(mem_erase.mp m).1.symm⟩

variable [Fintype α] {Z : Rep α → R3}

def trace (L : α → Site R3) (x : R3) (Z : Rep α → R3) (y : R3) (i : α) :=
  ray L x Z y i '' Set.Icc (0:ℝ) 1

@[simp] theorem direction_unit (h : ‖v‖ = 1) : direction v = v := by
  rw [direction,h,inv_one,one_smul]

namespace Spoke

variable [Nonempty α] (h : Spoke L x t y i) (f : Link L x t Z)
include h f

theorem raw_unit (m : s ∈ Set.Icc (0:ℝ) 1) : 0 < ‖rawSpoke L x Z y i s‖ := by
  rcases m.1.eq_or_lt with q|q
  · simp [← q,rawSpoke,chord,h.unit f]
  obtain ⟨j,hj,e⟩ := second_label h.multi h.wins
  have a := f.slice.sub h.sphere hj
  have b := h.strict f a e q m.2
  apply norm_pos_iff.mpr
  intro u
  unfold ray at b
  rw [u,direction,smul_zero,smul_zero,add_zero] at b
  exact b.not_ge ((exact_winners _ _).win a _)

theorem sphere_ray (m : s ∈ Set.Icc (0:ℝ) 1) : ‖ray L x Z y i s‖ = 1 :=
  dir_unit (h.raw_unit f m)

omit [Nonempty α] in
theorem first : ray L x Z y i 0 = direction (y-x) := by
  simpa only [ray,rawSpoke,chord,sub_zero,one_smul,zero_smul,add_zero] using direction_unit (h.unit f)

theorem last : ray L x Z y i 1 = Z (key L x y i) := by
  simpa only [ray,rawSpoke,chord,sub_self,one_smul,zero_smul,zero_add] using
    direction_unit (h.target f).unit

theorem path : JoinedIn (trace L x Z y i) (direction (y-x)) (Z (key L x y i)) := by
  have r : Continuous (rawSpoke L x Z y i) := by unfold rawSpoke chord; fun_prop
  have c : ContinuousOn (ray L x Z y i) (Set.Icc (0:ℝ) 1) :=
    (r.norm.continuousOn.inv₀ (fun _ m => (h.raw_unit f m).ne')).smul r.continuousOn
  have g : Continuous (fun s : I => ray L x Z y i s.val) := c.restrict
  exact ⟨⟨⟨_,g⟩,h.first f,h.last f⟩,fun s => ⟨s,s.property,rfl⟩⟩

theorem interior (p : 0 < s) (q : s ≤ 1) :
    Exact L {i} (x+t • ray L x Z y i s) := by
  have m : dist (x+t • ray L x Z y i s) x = t := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos f.slice.pos,h.sphere_ray f ⟨p.le,q⟩,mul_one]
  apply Exact.of_ties (singleton_nonempty i)
  · intro j a k b
    rw [mem_singleton.mp a,mem_singleton.mp b]
  · intro j a k b
    rw [mem_singleton.mp a]
    by_cases v : k ∈ winners L x
    · exact h.strict f v (fun e => b (mem_singleton.mpr e.symm)) p q
    · exact f.slice.outside _ m _ (h.label f) _ v

theorem on_side (p : 0 < s) (q : s ≤ 1) (u : ¬ Alone L (winners L x) x i) :
    0 < sign (key L x y i).2 * inner ℝ (L i).u (ray L x Z y i s) := by
  have e := key_shared (y:=y) u
  have a := mul_nonneg (sub_nonneg.mpr q)
    (show 0 ≤ sign (key L x y i).2 * inner ℝ (L i).u (direction (y-x)) by
      rw [e]; exact abs_nonneg _)
  have b := mul_pos p (h.target f).own
  have v : 0 < sign (key L x y i).2 * inner ℝ (L i).u (rawSpoke L x Z y i s) := by
    rw [rawSpoke,chord_dot,mul_add,mul_left_comm _ (1-s),mul_left_comm _ s]
    exact add_pos_of_nonneg_of_pos a b
  rw [ray,direction,real_inner_smul_right,mul_left_comm]
  exact mul_pos (inv_pos.mpr (h.raw_unit f ⟨p.le,q⟩)) v

theorem cases_trace (m : v ∈ trace L x Z y i) :
    (x+t • v = y ∧ 2 ≤ mult L (x+t • v)) ∨
    (Exact L {i} (x+t • v) ∧ (¬ Alone L (winners L x) x i →
       0 < sign (key L x y i).2 * inner ℝ (L i).u v)) := by
  obtain ⟨s,a,rfl⟩ := m
  rcases a.1.eq_or_lt with e|e
  · rw [← e,h.first f,h.at_center]
    exact .inl ⟨rfl,h.multi⟩
  · exact .inr ⟨h.interior f e a.2,h.on_side f e a.2⟩

theorem apart (g : Spoke L x t z j) (ne : y ≠ z) (u : key L x y i ≠ key L x z j) :
    Disjoint (trace L x Z y i) (trace L x Z z j) := by
  apply Set.disjoint_left.mpr
  intro v m n
  rcases h.cases_trace f m with a|a <;> rcases g.cases_trace f n with b|b
  · exact ne (a.1.symm.trans b.1)
  · have l := a.2
    simp [mult,winners_eq b.1] at l
  · have l := b.2
    simp [mult,winners_eq a.1] at l
  · have e := Finset.singleton_inj.mp (a.1.unique b.1)
    subst j
    apply u
    by_cases q : Alone L (winners L x) x i
    · rw [key_alone q,key_alone q]
    · exact Prod.ext rfl (signed_unique (a.2 q) (b.2 q))

end Spoke

end Voronoi.Arbitrary
