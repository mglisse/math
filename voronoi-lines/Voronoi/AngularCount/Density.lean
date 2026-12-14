import Voronoi.AngularCount.Assign

/-!
# The endpoint count on every restriction yields a bounded cover
-/

namespace Voronoi.AngularCount

open Finset Exponent Exponent.Count Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β : Type} {m n h k q l : ℕ} {a b c d t x y z : α} {E : Finset (α × α)}
variable {r : α → ℕ} {w : α → α → ℝ} {p u : α → ℝ} {s v J : ℝ}
variable {F : α → α → Prop} {left : α → Prop}

theorem thin (q' : Rules F p r w J) (sub : ∀ e ∈ E, F e.1 e.2) :
    Thin Prod.fst Prod.snd E 4 := by
  by_cases ne : E.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact Nat.zero_le _
  obtain ⟨⟨a,b⟩,_⟩ := ne
  letI : Nonempty α := ⟨a⟩
  have g : ∀ e ∈ E, ∃ y ∈ Vert E, ∃ bit, Claim E p r w J e.1 e.2 y bit :=
    fun e m => assign q' sub m
  choose! Y h using g
  choose! Z h' using fun e m => (h e m).2
  let D := Vert E ×ˢ (univ : Finset (Bool × Bool))
  have card : E.card ≤ D.card := by
    refine card_le_card_of_injOn (fun e => (Y e,Z e))
      (fun e m => mem_product.mpr ⟨(h e m).1,mem_univ _⟩) ?_
    intro e m f k a
    obtain ⟨a1,a2⟩ := Prod.mk.inj a
    have d := h' e m
    rw [a1,a2] at d
    exact recover q' sub m k d (h' _ k)
  apply card.trans
  rw [show D.card = (Vert E).card * 4 by simp [D],mul_comm]
  exact Nat.mul_le_mul_left _ (card_union_le _ _)

theorem sparse [Fintype α] [DecidableEq α] {V : Finset α} (q' : Rules F p r w J)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y) :
    Sparse V F q 16 := by
  let U := univ.filter (fun e : α × α => F e.1 e.2)
  have bound : ∀ E ⊆ U, Thin Prod.fst Prod.snd E 4 :=
    fun E s => thin q' fun _ m => (mem_filter.mp (s m)).2
  exact (peel bound).sparse lr fun x y g =>
    ⟨(x,y),mem_filter.mpr ⟨mem_univ _,g⟩,rfl,rfl⟩

end
end Voronoi.AngularCount
