import Voronoi.Perturb.Density

/-!
# Regular equality triples, with or without other winners
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

def Separate (L : α → Site R3) (T : Finset α) (x : R3) :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (L i).foot x ≠ (L j).foot x

theorem Separate.mono (h : Separate L T x) (g : S ⊆ T) : Separate L S x :=
  fun i hi j hj => h i (g hi) j (g hj)

theorem sub_ties (h : x ∈ ties L T) (g : S ⊆ T) : x ∈ ties L S :=
  fun i hi j hj => h i (g hi) j (g hj)

structure Triple (L : α → Site R3) (U : Finset α) (x : R3) : Prop where
  card : U.card = 3
  equal : x ∈ ties L U
  diff : Separate L U x

theorem Triple.regular (h : Triple L U x) : Regular L U x := by
  let B : U → Site R3 := fun i => L i
  have w : Exact B Finset.univ x := by
    intro i
    exact ⟨fun _ j => (h.equal j j.property i i.property).le,fun _ => mem_univ _⟩
  have g : Regular B Finset.univ x := w.regular (by simp [h.card]) (by
    intro i _ j _ d
    exact h.diff i i.property j j.property (fun e => d (Subtype.ext e)))
  intro c
  obtain ⟨v,f⟩ := g (fun i => c i)
  exact ⟨v,fun i hi j hj => f ⟨i,hi⟩ (mem_univ _) ⟨j,hj⟩ (mem_univ _)⟩

structure Order3 (U : Finset α) where
  i : α
  j : α
  k : α
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  list : U = {i,j,k}

theorem order_exists (h : U.card = 3) : Nonempty (Order3 U) := by
  obtain ⟨i,j,k,a,b,c,d⟩ := Finset.card_eq_three.mp h
  exact ⟨i,j,k,a,b,c,d⟩

theorem triple_card (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    ({i,j,k} : Finset α).card = 3 :=
  Finset.card_eq_three.mpr ⟨_,_,_,a,b,c,rfl⟩

theorem triple_sub (a : i ∈ T) (b : j ∈ T) (c : k ∈ T) : ({i,j,k} : Finset α) ⊆ T :=
  Finset.insert_subset a (Finset.insert_subset b (Finset.singleton_subset_iff.mpr c))

theorem tie_two : x ∈ ties L {i,j} ↔ (L j).score x = (L i).score x := by
  constructor
  · intro h
    exact h j (by simp) i (by simp)
  · intro e a ha b hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | rfl | exact e | exact e.symm

namespace Order3

variable (o : Order3 U)

theorem left : o.i ∈ U := by simpa only [o.list] using
  (show o.i ∈ ({o.i,o.j,o.k} : Finset α) by simp)
theorem mid : o.j ∈ U := by simp [o.list]
theorem right : o.k ∈ U := by simp [o.list]

theorem tied : x ∈ ties L U ↔
    (L o.j).score x = (L o.i).score x ∧ (L o.k).score x = (L o.i).score x := by
  constructor
  · exact fun h => ⟨h o.j o.mid o.i o.left,h o.k o.right o.i o.left⟩
  · rintro ⟨a,b⟩
    have e (i) (hi : i ∈ U) : (L i).score x = (L o.i).score x := by
      rw [o.list,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> first | rfl | assumption
    exact fun i hi j hj => (e i hi).trans (e j hj).symm

theorem solve_two (h : Triple L U x) (a b : ℝ) :
    ∃ d : R3, inner ℝ ((L o.j).foot x - (L o.i).foot x) d = a ∧
      inner ℝ ((L o.k).foot x - (L o.i).foot x) d = b := by
  obtain ⟨d,f⟩ := h.regular (fun i => if i = o.i then 0 else if i = o.j then a else b)
  refine ⟨d,?_,?_⟩
  · simpa [o.ij.symm] using f o.j o.mid o.i o.left
  · simpa [o.ik.symm,o.jk.symm] using f o.k o.right o.i o.left

def Independent (L : α → Site R3) (x v : R3) : Prop :=
  ∀ p : R3, inner ℝ ((L o.j).foot x - (L o.i).foot x) p = 0 →
    inner ℝ ((L o.k).foot x - (L o.i).foot x) p = 0 → inner ℝ v p = 0 → p = 0

theorem independent (h : Triple L U x) (w : R3)
    (b : inner ℝ ((L o.j).foot x - (L o.i).foot x) w = 0)
    (c : inner ℝ ((L o.k).foot x - (L o.i).foot x) w = 0)
    (d : inner ℝ v w ≠ 0) : o.Independent L x v := by
  let A := (innerSL ℝ ((L o.j).foot x - (L o.i).foot x)).prod
    ((innerSL ℝ ((L o.k).foot x - (L o.i).foot x)).prod (innerSL ℝ v))
  have onto : Function.Surjective A.toLinearMap := by
    rintro ⟨a,e,z⟩
    obtain ⟨y,h₁,h₂⟩ := o.solve_two h a e
    refine ⟨y + ((z - inner ℝ v y) / inner ℝ v w) • w,?_⟩
    simp only [A,ContinuousLinearMap.coe_coe,ContinuousLinearMap.prod_apply,innerSL_apply_apply,
      inner_add_right,real_inner_smul_right,b,c,h₁,h₂,mul_zero,add_zero,div_mul_cancel₀ _ d,
      add_sub_cancel]
  have rank : Module.finrank ℝ R3 = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    simp [Module.finrank_prod]
  have inv := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr onto
  intro p l m n
  apply inv
  rw [map_zero]
  exact Prod.ext l (Prod.ext m n)

theorem direction (h : Triple L U x) : ∃ v, o.Independent L x v := by
  obtain ⟨w,ne,b,c⟩ := common_normal ((L o.j).foot x - (L o.i).foot x)
    ((L o.k).foot x - (L o.i).foot x)
  refine ⟨w,o.independent h w b c ?_⟩
  rw [real_inner_self_eq_norm_sq]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ne)

end Order3

end Voronoi.Arbitrary
