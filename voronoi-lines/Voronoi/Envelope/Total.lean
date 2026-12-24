import Voronoi.Envelope.Events

/-!
# Counting isolated pairs of binding inequalities on a sheet
-/

namespace Voronoi.Envelope

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {α : Type} {S : Finset α} {a b c k x : α}
variable {d e t u v w z l h : ℝ} {M T : Finset ℝ} {m n p q r s : ℕ}
variable {C : Sheet} {P Q : Obstacle} {L : α → Obstacle}

open Agreement
variable {β : Type} {R : Finset β} {i j : β → ℝ} {f : ℕ → ℕ}

def Distinct (R : Finset β) (i j : β → ℝ) :=
  ∀ x ∈ R, ∀ y ∈ R, i x = i y → j x = j y → x = y

variable [LinearOrder α]

theorem same_sides (a : AgreeOff s) (b : LiftOff p)
    (w : Columns.Allowance (2*s) p f) (small : S.card ≤ n)
    (inj : Distinct R i j) (obs : ∀ x ∈ R, Event L S d e (i x) (j x)) :
    R.card ≤ S.card*f n := by
  have one : Set.InjOn i R := by
    intro x hx y hy k
    have r := obs _ hx
    rw [k] at r
    exact inj _ hx _ hy k (r.unique (obs _ hy))
  rw [← card_image_of_injOn one]
  apply parameters (d:=d) (e:=e) (L:=L) a b w small
  intro t m
  obtain ⟨x,l,rfl⟩ := mem_image.mp m
  exact ⟨_,obs _ l⟩

omit [LinearOrder α] in
def Price (f : ℕ → ℕ) :=
  ∀ n : ℕ, ∀ ⦃α β : Type⦄ [LinearOrder α] (L : α → Obstacle) (S : Finset α),
    S.card ≤ n → ∀ (R : Finset β) (i j : β → ℝ), Distinct R i j →
    (∀ x ∈ R, Meet L S (i x) (j x)) → R.card ≤ S.card*f n

theorem count (r : ℕ) : ∃ f, Bound r f ∧ Price f := by
  obtain ⟨s,a⟩ := agree_exists
  obtain ⟨p,b⟩ := lift_exists
  obtain ⟨f,g,w⟩ := Columns.table (2*s) p r
  let U := sides ×ˢ sides
  refine ⟨_,(Bound.const U.card).mul g,?_⟩
  intro n α β _ L S small R i j inj obs
  let G (c : ℝ × ℝ) := R.filter fun x => Event L S c.1 c.2 (i x) (j x)
  have incl : R ⊆ U.biUnion G := by
    intro x m
    obtain ⟨c,l,h⟩ := (obs x m).event
    exact mem_biUnion.mpr ⟨c,l,mem_filter.mpr ⟨m,h⟩⟩
  have bill (c : ℝ × ℝ) (_ : c ∈ U) : (G c).card ≤ S.card*f n := by
    apply same_sides (L:=L) (d:=c.1) (e:=c.2) (i:=i) (j:=j) a b w small
    · exact fun _ u _ v => inj _ (mem_filter.mp u).1 _ (mem_filter.mp v).1
    · exact fun _ m => (mem_filter.mp m).2
  refine (((card_le_card incl).trans card_biUnion_le).trans
    (sum_le_card_nsmul _ _ _ bill)).trans_eq ?_
  rw [smul_eq_mul,mul_left_comm]

end
end Voronoi.Envelope
