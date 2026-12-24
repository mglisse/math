import Voronoi.Sheets.Three

/-!
# A uniform count at one index from the square range theorem
-/

namespace Voronoi.Sheets

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {R : ↥S.M → ℝ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
open Tables
variable {H : S.label × S.label → Finset (Node f)} {p q : ↥S.M → Node f}
variable {L : ℕ} {Y : R3} {g : ℕ → ℕ}

open Paths
variable {c J : ℝ} {w : ℕ → ℝ}

def Fixed (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (b : ↥S.M → ℕ) (w : ℕ → ℝ) :=
  ∀ i : ↥S.M, 0 ≤ w (b i) ∧ w (b i)*a i.val ≤ 1 ∧ 1 ≤ w (b i)^2*a i.val

variable (d : Page S a t n b x y z) (u : Fixed S a b w)
include d u

theorem applies (h : ∀ i ∈ A, b i = m) (l : 0 ≤ w m) :
    Precision.law.applies (S.within (marks A) (marks_sub A)) := by
  refine ⟨S.d,fun i => a i*S.d i,?_,w m,l,?_⟩
  · intro j hj
    have e := (marks_sub A) hj
    obtain ⟨p,q⟩ := d.routes.band _ e
    unfold Breadth.BroadAt at p
    rw [one_mul] at p
    exact ⟨rfl,p,q⟩
  intro j hj
  obtain ⟨i,v,rfl⟩ := mem_image.mp (show j ∈ marks A from hj)
  have pd := S.positive_d _ i.property
  have pa := d.routes.pa _ i.property
  rw [← h i v]
  have z₀ := (u i).2
  have l₀ := sq_pos_of_pos pd
  rw [le_div_iff₀ (mul_pos pa pd),div_le_iff₀ (mul_pos pa pd)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right z₀.1 l₀.le]
  linarith only [mul_le_mul_of_nonneg_right z₀.2 l₀.le,l₀]

theorem fixed (cost : Guard.Pays (χ:=χ) Precision.law.applies g) :
    One univ b x y z (g (levels S.n)) := by
  intro A _ m h
  rcases A.eq_empty_or_nonempty with l|⟨i,u₀⟩
  · rw [l,card_empty]; exact Nat.zero_le _
  have l := (u i).1
  rw [h _ u₀] at l
  have v := cost _ (applies d u h l)
  rw [mul_comm]
  exact ((marks_size A).symm.le.trans v).trans (Nat.mul_le_mul_right _ (pairs d A))

end
end Voronoi.Sheets
