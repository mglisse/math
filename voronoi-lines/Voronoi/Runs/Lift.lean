import Voronoi.Runs.Costs

/-!
# Reduction from named occurrences to ordinary edges

Place a cyclically shifted perfect matching above each name, giving
different shifts to different names. The length and the density bound
are unchanged. Both terms in the final count scale by the group size.
-/

namespace Voronoi.Runs

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι G : Type} [Fintype α] [LinearOrder ι] [AddCommGroup G] [Fintype G]
variable {A : β × β → Finset ι} {E : Finset (β × β)} {P : α → Finset ι}
variable {T : Finset ι} {f : β → α} {b D m X Y : ℕ}

def shift (f : β → α) (j : E ↪ G) (a : E × G) : (α × G) × (α × G) :=
  ((f a.1.val.1,a.2),(f a.1.val.2,a.2 + j a.1))

omit [Fintype α] [Fintype G] in
theorem shift_inj (f : β → α) (j : E ↪ G) : Function.Injective (shift f j) := by
  intro u v e
  have x : u.2 = v.2 := congrArg (fun w => w.1.2) e
  have y : u.2 + j u.1 = v.2 + j v.1 := congrArg (fun w => w.2.2) e
  rw [x] at y
  exact Prod.ext (j.injective (add_left_cancel y)) x

omit [Fintype α] in
/-- Adding the costs of all the copies of a name never exceeds
the cost at the cheaper of the two original endpoints. -/
theorem sum_shift (f : β → α) (j : E ↪ G) (rate : α × G → ℕ) (u : E) :
    ∑ i, min (rate (shift f j (u,i)).1) (rate (shift f j (u,i)).2) ≤
      min (∑ i, rate (f u.val.1,i)) (∑ i, rate (f u.val.2,i)) := by
  refine le_min (sum_le_sum fun _ _ => min_le_left _ _) ?_
  exact (sum_le_sum fun _ _ => min_le_right _ _).trans_eq
    (Equiv.sum_comp (Equiv.addRight (j u)) (fun i => rate (f u.val.2,i)))

theorem shift_test (l : Test f E A b D) (j : E ↪ G)
    {B : (α × G) × (α × G) → Finset ι}
    (exact_time : ∀ a, B (shift f j a) = A a.1.val) :
    Limit (univ.image (shift f j)) B b D := by
  rintro H h ⟨q,g,z⟩ rate
  let U := univ.filter (fun a : E => ∃ i, shift f j (a,i) ∈ H)
  have incl : H ⊆ (U ×ˢ univ).image (shift f j) := by
    intro w mw
    obtain ⟨⟨a,i⟩,_,rfl⟩ := mem_image.mp (h mw)
    exact mem_image.mpr ⟨(a,i),mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,i,mw⟩,mem_univ _⟩,rfl⟩
  let F := U.image Subtype.val
  have sub : F ⊆ E := image_subset_iff.mpr (fun a _ => a.property)
  have lift (e : F) : ∃ a : E × G, shift f j a ∈ H ∧ a.1.val = e.val := by
    obtain ⟨u,m,d⟩ := mem_image.mp e.property
    obtain ⟨i,r⟩ := (mem_filter.mp m).2
    exact ⟨(u,i),r,d⟩
  choose a mem same using lift
  let p (e : F) : H := ⟨shift f j (a e),mem e⟩
  have many : Many F A b := by
    refine ⟨fun i e => q i (p e),?_,fun _ _ lt e c => z _ _ lt (p e) (p c)⟩
    intro i e
    have d := g i (p e)
    rwa [show (p e).val = shift f j (a e) from rfl,exact_time,same] at d
  have t := l _ sub many (fun x => ∑ i, rate (x,i))
  unfold F at t
  rw [sum_image Subtype.val_injective.injOn] at t
  refine (sum_le_sum_of_subset incl).trans ?_
  rw [sum_image (shift_inj f j).injOn,sum_product,Fintype.sum_prod_type rate]
  exact (sum_le_sum fun u _ => sum_shift f j rate u).trans t

theorem from_matching (j : E ↪ G) (est : Estimate b m X Y) (size : T.card ≤ m)
    (w : Inside E A T) (p : Valid P T) (c : Charged E A (P ∘ f))
    (l : Test f E A b D) :
    mass E A ≤ X * E.card + Y * D * weight P := by
  let B := Function.extend (shift f j) (fun u => A u.1.val) (fun _ => ∅)
  have t (a) : B (shift f j a) = A a.1.val :=
    (shift_inj f j).extend_apply _ _ _
  let N := univ.image (shift f j)
  let W (x : α × G) := P x.1
  have inside : Inside N B T := by
    intro e h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    rw [t]
    exact w _ u.1.property
  have charge : Charged N B W := by
    intro e h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    rw [t]
    exact c _ u.1.property
  have lim := est size inside (show Valid W T from fun x => p x.1) (shift_test l j t) charge
  have len : mass N B = Fintype.card G * mass E A := by
    unfold mass N
    rw [sum_image (shift_inj f j).injOn,Fintype.sum_prod_type]
    simp_rw [t,sum_const,card_univ,smul_eq_mul]
    rw [← mul_sum,← sum_attach E]
    rfl
  have num : N.card = E.card * Fintype.card G := by
    unfold N
    rw [card_image_of_injective _ (shift_inj f j),card_univ,Fintype.card_prod,
      Fintype.card_coe]
  have cost : weight W = Fintype.card G * weight P := by
    simp [weight,W,Fintype.sum_prod_type,mul_sum]
  rw [len,num,cost] at lim
  exact Nat.le_of_mul_le_mul_left (lim.trans_eq (by ring)) (Fintype.card_pos (α:=G))

/-- Any ordinary estimate works as stated with names, without
an extra factor and without conditions on their order. The test
must count the names with multiplicity. -/
theorem from_ordinary (est : Estimate b m X Y) (size : T.card ≤ m)
    (w : Inside E A T) (p : Valid P T) (c : Charged E A (P ∘ f))
    (l : Test f E A b D) :
    mass E A ≤ X * E.card + Y * D * weight P := by
  let G := ZMod (E.card+1)
  have big : Fintype.card E ≤ Fintype.card G := by simp [G,ZMod.card]
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le big
  exact from_matching j est size w p c l

end
end Voronoi.Runs
