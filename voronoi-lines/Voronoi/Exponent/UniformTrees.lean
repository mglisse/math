import Voronoi.Exponent.TreeBudget

/-!
# Common numerical parameters for spatial and ordered hierarchies

One fixed K suffices for all spatial stages, since extra separation
only helps. The additive term in the level count is fixed before n.
Outside an active subfamily the key can have any value in its image.
-/

namespace Voronoi.Exponent.Budget

open Finset Count
open scoped Classical

variable {E α ι : Type*} [MetricSpace E] {S : Finset ι}
variable {K u : ℝ} {D F J n : ℕ}

structure Constants (E : Type*) [MetricSpace E] (K : ℝ) (D F J : ℕ) : Prop where
  pk : 0 ≤ K
  pd : 0 < D
  unit : Spatial.Packing E 1 D
  wide : Spatial.Packing E (2*(K+1)) F
  gap : 16*(K+1) ≤ 2^J

theorem constants (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (pk : 0 ≤ K) : ∃ D F J, Constants V K D F J := by
  obtain ⟨D,a⟩ := Spatial.packing V 1
  obtain ⟨F,b⟩ := Spatial.packing V (2*(K+1))
  obtain ⟨J,c⟩ := pow_unbounded_of_one_lt (16*(K+1)) (by norm_num : (1:ℝ) < 2)
  exact ⟨D+1,F,J,pk,Nat.succ_pos _,fun ℓ r p x U d s =>
    (a ℓ r p x U d s).trans (Nat.mul_le_mul_right ℓ (Nat.le_succ D)),b,c.le⟩

theorem key_space [Nonempty α] (f : ι → α) (size : S.card ≤ n^4) (pn : 1 ≤ n) :
    ∃ (T : Finset α) (key : ι → α), (∀ i ∈ S, key i = f i) ∧ (∀ i, key i ∈ T) ∧
      T.card ≤ n^4 ∧ (S.Nonempty → T = S.image f) := by
  rcases S.eq_empty_or_nonempty with z|ne
  · obtain ⟨x⟩ := (inferInstance : Nonempty α)
    subst S
    exact ⟨{x},fun _ => x,by simp,by simp,by simpa using one_le_pow₀ (n:=4) pn,by simp⟩
  obtain ⟨j,hj⟩ := ne
  let key := fun i => if i ∈ S then f i else f j
  refine ⟨S.image f,key,fun i hi => if_pos hi,?_,card_image_le.trans size,fun _ => rfl⟩
  intro i
  unfold key
  split
  · next hi => exact mem_image_of_mem f hi
  · exact mem_image_of_mem f hj

structure Adapted (p : Hierarchy ι α D F) (S : Finset ι) (f : ι → α) (h : ℕ) : Prop where
  agrees : ∀ i ∈ S, p.key i = f i
  ground : S.Nonempty → p.S = S.image f
  height : p.S.card ≤ F^h

theorem ordered [Nonempty α] [LinearOrder α] (pd : 0 < D) (pn : 1 ≤ n)
    (pu : 0 < u) (f : ι → α) (size : S.card ≤ n^4) :
    ∃ p : Hierarchy ι α (branch n u D) (factor n u),
      Adapted p S f (depth u) ∧ Ordered.Valid p := by
  obtain ⟨T,key,a,mem,small,full⟩ := key_space f size pn
  have large : 2*factor n u ≤ branch n u D :=
    (Nat.mul_le_mul_right _ (show 2 ≤ 2*D by omega)).trans (Nat.le_succ _)
  obtain ⟨p,eq,k,v⟩ := Ordered.hierarchy key mem (Nat.succ_pos _) large
  exact ⟨p,⟨by rwa [k],by rwa [eq],eq ▸ small.trans (shrink pn pu)⟩,v⟩

theorem spatial [Nonempty E] (c : Constants E K D F J) (pn : 1 ≤ n)
    (pu : 0 < u) (f : ι → E) (size : S.card ≤ n^4) :
    ∃ p : Hierarchy ι E (branch n u D) (factor n u),
      Adapted p S f (depth u) ∧ Spatial.Valid p K ((levels n+J)*F+2) := by
  obtain ⟨T,key,a,mem,small,full⟩ := key_space f size pn
  have pd := c.pd
  have pf := (factor_size pn pu).1
  obtain ⟨p,eq,k,v⟩ := Spatial.hierarchy key mem small c.unit pd c.pk c.wide
    (gap pn c.pk c.gap) (by positivity : 0 < 2*D*factor n u) le_rfl
  exact ⟨p,⟨by rwa [k],by rwa [eq],eq ▸ small.trans (shrink pn pu)⟩,v⟩

theorem ordinary (n F J : ℕ) : (levels n+J)*F+2+1 ≤ ((J+1)*F+3)*levels n := by
  have p := levels_pos n
  have b := Nat.mul_le_mul_left (J*F) p
  linarith only [b,p]

theorem groups_cost (size : S.card ≤ n^4) (F : ℕ) :
    (Nat.log 2 S.card+1)*F ≤ F*levels n := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right size) _)

end Voronoi.Exponent.Budget
