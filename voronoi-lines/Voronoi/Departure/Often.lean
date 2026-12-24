import Voronoi.Exposure.Loss
import Voronoi.Axial.Statistic

/-!
# Passing from many observations to three consecutive usable ones
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j h l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A B H K ε δ : ℝ} {X Y O : R3}

def Often (q : ℕ) (P : Fin n → Prop) : Prop :=
  ∃ e : Fin q ↪o Fin n, ∀ j, P (e j)

theorem often (p : Usually k P) (h : q+k ≤ n) : Often q P := Exposure.suborder p h

theorem unless_often (h : ¬Often q (fun k => ¬P k)) : Usually q P := by
  by_contra w
  unfold Usually at w
  obtain ⟨U,sub,eq⟩ := le_card_iff_exists_subset_card.mp (le_of_not_ge w)
  exact h ⟨U.orderEmbOfFin eq,fun k =>
    (mem_filter.mp (sub (orderEmbOfFin_mem U eq k))).2⟩

theorem Often.mp (h : Often q P) (w : ∀ k, P k → Q k) : Often q Q := by
  obtain ⟨e,g⟩ := h
  exact ⟨e,fun i => w _ (g i)⟩

theorem Often.pick (h : Often q P) (u : Usually k Q) (w : p+k ≤ q) :
    Often p (fun i => P i ∧ Q i) := by
  obtain ⟨e,g⟩ := h
  obtain ⟨d,v⟩ := often (u.sub e.injective) w
  exact ⟨d.trans e,fun i => ⟨g _,v i⟩⟩

theorem often_or (h : Usually k (fun i => P i ∨ Q i)) (w : q+(q+k) ≤ n) :
    Often q P ∨ Often q Q := by
  by_cases a : Often q P
  · exact .inl a
  have b : Usually q (fun i => ¬P i) :=
    unless_often fun e => a (e.mp fun _ t => not_not.mp t)
  exact .inr (often ((b.and h).imp (fun _ t => t.2.resolve_left t.1)) w)

theorem one_loss (u : ∀ ⦃i j⦄, ¬P i → ¬P j → i = j) : Usually 1 P := by
  exact card_le_one.mpr (fun _ i _ j => u (mem_filter.mp i).2 (mem_filter.mp j).2)

theorem some_step (u : Usually k P) (w : k < n) : ∃ i, P i := by
  obtain ⟨i,_,h⟩ := u.meet (U:=univ) (by simpa)
  exact ⟨i,h⟩

theorem Often.three (h : Often 3 P) :
    ∃ i j k, i < j ∧ j < k ∧ P i ∧ P j ∧ P k := by
  obtain ⟨e,w⟩ := h
  exact ⟨e 0,e 1,e 2,e.strictMono (by decide),e.strictMono (by decide),w _,w _,w _⟩

theorem interior (g : Usually k P)
    (u : ∀ i j l, i < j → j < l → P i → P j → P l → Q j) : Usually (3+k) Q := by
  apply unless_often
  intro h
  obtain ⟨i,j,l,ij,jl,t,v,r⟩ := (h.pick g (le_refl (3+k))).three
  exact v.1 (u _ _ _ ij jl t.2 v.2 r.2)

end
end Voronoi.Departure
