import Voronoi.Perturb.Translation

/-!
# Simultaneous avoidance of exceptional parameters on a finite grid
-/

namespace Voronoi.Exponent

open Set Filter Finset Nearest
open scoped Classical Topology

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L B : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}
variable {v w : α → E} {s t : ℝ} {m n : ℕ}

namespace Grid

variable {ι : Type} [Fintype ι]

noncomputable def setAt (x : ι → Fin n) (i : ι) (k : Fin n) : ι → Fin n :=
  fun j => if i = j then k else x j

theorem fiber (P : (ι → Fin n) → Prop) (i : ι)
    (h : ∀ x, (Finset.univ.filter fun k => ¬ P (setAt x i k)).card ≤ m) :
    (Finset.univ.filter fun x => ¬ P x).card * n ≤ Fintype.card (ι → Fin n) * m := by
  let V := Finset.univ.filter fun x => ¬ P x
  let B (x) := (Finset.univ.filter fun k => ¬ P (setAt x i k)).image (fun k => (x,k))
  let swap (z : (ι → Fin n) × Fin n) := (setAt z.1 i z.2,z.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨x,k⟩
    refine Prod.ext ?_ ?_
    · funext j
      by_cases a : i = j <;> simp [swap,setAt,a]
    · simp [swap,setAt]
  have sub : MapsTo swap (V ×ˢ Finset.univ : Finset ((ι → Fin n) × Fin n))
      (Finset.univ.biUnion B) := by
    rintro ⟨x,k⟩ hx
    have d := (mem_filter.mp (mem_product.mp hx).1).2
    have e : setAt (setAt x i k) i (x i) = x := congrArg Prod.fst (inv (x,k))
    exact mem_biUnion.mpr ⟨_,mem_univ _,mem_image.mpr
      ⟨x i,mem_filter.mpr ⟨mem_univ _,by rw [e]; exact d⟩,rfl⟩⟩
  have b (x) (_ : x ∈ Finset.univ) : (B x).card ≤ m := card_image_le.trans (h x)
  have a := (Finset.card_le_card_of_injOn _ sub inv.injective.injOn).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum b))
  simpa only [V,card_product,card_univ,Fintype.card_fin,sum_const,smul_eq_mul] using a

theorem avoid (P : ι → (ι → Fin n) → Prop) (size : Fintype.card ι * m < n)
    (bad : ∀ i x, (Finset.univ.filter fun k => ¬ P i (setAt x i k)).card ≤ m) :
    ∃ x, ∀ i, P i x := by
  haveI : NeZero n := ⟨(Nat.zero_le _ |>.trans_lt size).ne'⟩
  let B (i : ι) := (Finset.univ.filter fun x => ¬ P i x)
  have h (i) (_ : i ∈ Finset.univ) : (B i).card * n ≤ Fintype.card (ι → Fin n) * m :=
    fiber (P i) i (bad i)
  by_contra! e
  have cover : (Finset.univ : Finset (ι → Fin n)) ⊆ Finset.univ.biUnion B := by
    intro x _
    obtain ⟨i,d⟩ := e x
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,d⟩⟩
  have f := Nat.mul_le_mul_right n ((Finset.card_le_card cover).trans Finset.card_biUnion_le)
  rw [card_univ,sum_mul] at f
  have g := f.trans (Finset.sum_le_sum h)
  rw [sum_const,card_univ,smul_eq_mul,mul_left_comm] at g
  exact (Nat.mul_lt_mul_of_pos_left size Fintype.card_pos).not_ge g

end Grid

end Voronoi.Exponent
