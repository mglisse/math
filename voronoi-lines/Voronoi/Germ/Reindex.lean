import Voronoi.Germ.Defects

/-!
# Transferring records to the sampled lines
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

/-- Forget that the labels of a set belong to the sample. -/
def whole (U : Finset V) := U.image Subtype.val

theorem whole_mem {U : Finset V} {i : V} : i.val ∈ whole U ↔ i ∈ U := by
  simp [whole]

theorem whole_sub (U : Finset V) : whole U ⊆ V := by
  intro i m
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  exact j.property

theorem whole_card (U : Finset V) : (whole U).card = U.card :=
  card_image_of_injective U Subtype.val_injective

theorem whole_inside (h : T ⊆ V) : whole (inside V T) = T := by
  ext i
  by_cases m : i ∈ V
  · exact (whole_mem (i:=⟨i,m⟩)).trans inside_mem
  · exact iff_of_false (fun a => m (whole_sub _ a)) (fun a => m (h a))

theorem inside_whole (U : Finset V) : inside V (whole U) = U := by
  ext i
  rw [inside_mem,whole_mem]

theorem whole_inj {U W : Finset V} (e : whole U = whole W) : U = W := by
  rw [← inside_whole U,e,inside_whole]

variable [Fintype α] {W : Finset V}

theorem win_sub (h : Record L V x (whole W)) {i : V} (m : i ∈ W) :
    i ∈ winners (sample L V) x := by
  apply (exact_winners _ _ _).mpr
  exact fun j => (exact_winners _ _).win (h.basic.2.2.1 (whole_mem.mpr m)) j

theorem win_up (h : Record L V x (whole W)) {i : V}
    (m : i ∈ winners (sample L V) x) : i.val ∈ winners L x := by
  have n := h.basic.2.1
  rw [whole_card] at n
  obtain ⟨j,mj⟩ := card_pos.mp (by omega : 0 < W.card)
  have w := (exact_winners (sample L V) x).win m j
  apply (exact_winners L x _).mpr
  exact fun k => ((exact_winners _ _).win (h.basic.2.2.1 (whole_mem.mpr mj)) k).trans w

theorem test_up (h : Record L V x (whole W)) {S : Finset V} (clear : ¬ Fault L (whole S) x)
    {i j : V} (a : i ∈ S) (b : j ∈ S) (ne : i ≠ j) (u : i ∈ W) (v : j ∈ W)
    (two : ∀ l ∈ S, l ∈ W → l = i ∨ l = j) :
    Exposed (sample L V) (S ∩ winners (sample L V) x) x i j := by
  have t (l) (ml : l ∈ whole S) (g : l ∈ whole W) : l = i.val ∨ l = j.val := by
    obtain ⟨r,p,rfl⟩ := mem_image.mp ml
    exact (two _ p (whole_mem.mp g)).imp (congrArg Subtype.val) (congrArg Subtype.val)
  obtain ⟨w,e,f⟩ := h.clears (whole_sub S) clear (whole_mem.mpr a) (whole_mem.mpr b)
    (fun z => ne (Subtype.ext z)) (whole_mem.mpr u) (whole_mem.mpr v) t
  refine ⟨w,e,?_⟩
  intro l m d g
  obtain ⟨p,q⟩ := mem_inter.mp m
  exact f l (mem_inter.mpr ⟨whole_mem.mpr p,win_up h q⟩)
    (fun e => d (Subtype.ext e)) (fun e => g (Subtype.ext e))

end
end Voronoi.Germ
