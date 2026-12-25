import Voronoi.SideRails.Separate

/-!
# Choosing the level by avoiding one interval for each projected intersection
-/

namespace Voronoi.SideRails

open Finset Exponent Exponent.Mixed CenterSlice TiltedLevel
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}
variable {F : Site E}

structure Free (A : α → Site E) (B : β → Site E) (f : Frame E) (O : E) (L : ℝ) : Prop where
  left : ∀ i k, Clear (A i) (A k) f O L
  right : ∀ j l, Clear (B j) (B l) (turn f) O L

theorem once (sep : 2*a < b/4)
    (u : ¬ Clear D F f O a) (v : ¬ Clear D F f O b) : False := by
  unfold Clear at u v
  push Not at u v
  obtain ⟨s,r,w,t,z⟩ := u
  obtain ⟨s',r',w',_⟩ := v
  exact z (two ((r.2.trans_lt sep).trans_le r'.1).ne w w' t)

theorem free [Fintype α] [Fintype β] {n : ℕ} (A : α → Site E) (B : β → Site E)
    (f : Frame E) (O : E) (p : Fin n → ℝ)
    (many : Fintype.card α ^ 2 + Fintype.card β ^ 2 < n)
    (sep : ∀ i j, i < j → 2*p i < p j/4) : ∃ i, Free A B f O (p i) := by
  let R (t : Fin n) : α × α ⊕ β × β → Prop :=
    Sum.elim (fun a => ¬Clear (A a.1) (A a.2) f O (p t))
      (fun a => ¬Clear (B a.1) (B a.2) (turn f) O (p t))
  by_contra! h
  have bad (t : Fin n) : ∃ a, R t a := by
    by_contra! z
    exact h t ⟨fun i j => Classical.byContradiction fun g => z (.inl (i,j)) g,
      fun i j => Classical.byContradiction fun g => z (.inr (i,j)) g⟩
  choose v w using bad
  have ne (i j : Fin n) (l : i < j) : v i ≠ v j := by
    intro eq
    have r := w i
    rw [eq] at r
    have s := w j
    revert r s
    cases v j <;> intro r s
    case inl a => exact once (sep i j l) (D:=A a.1) (F:=A a.2) (f:=f) (O:=O) r s
    case inr a => exact once (sep i j l) (D:=B a.1) (F:=B a.2) (f:=turn f) (O:=O) r s
  have inj : Function.Injective v := by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (ne i j l e).elim
    · exact l
    exact (ne j i l e.symm).elim
  have count := Fintype.card_le_of_injective v inj
  rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod] at count
  rw [sq,sq] at many
  exact many.not_ge count

end
end Voronoi.SideRails
