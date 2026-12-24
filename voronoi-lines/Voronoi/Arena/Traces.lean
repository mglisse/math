import Voronoi.Arena.Supply

/-!
# The middle labels in an ordered path
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {χ : Option ℕ} {S : Sample R3 χ} {a b c d : S.label}
variable {V W : Finset S.label} {Ω : Finset R3}
variable {F : Fin n → S.label → ℝ}

def Seen (S : Sample R3 χ) (f : Frame R3) (A B : ℝ) (O : R3) (a b c : S.label) :=
  ∃ W, S.Hit W a b ∧ View f A B O (S.X W) (S.L a) (S.L b) (S.L c)

theorem Seen.swap (w : Seen S f A B O a b c) : Seen S f A B O b a c := by
  obtain ⟨W,x,y⟩ := w
  exact ⟨W,x.symm,y.swap⟩

/-- Only one of the two comparison lines needs to pass close to the
origin at each of the outside observations. -/
structure Path (S : Sample R3 χ) (f : Frame R3) (l z : Fin n → ℝ) (O : R3)
    (F : Fin n → S.label → ℝ) (a b c d : S.label) : Prop where
  ac : a ≠ c
  bd : b ≠ d
  first : S.color a = S.color c
  last : S.color b = S.color d
  colors : S.color c ≠ S.color b
  cap : ∀ k, ∀ i ∈ ({a,b,c,d} : Finset S.label), Framed f (l k) (S.L i)
  order : ∀ k, F k a ≤ F k c ∧ F k c ≤ F k b ∧ F k b ≤ F k d
  left : ∀ k, Seen S f (l k) (z k) O a b c
  right : ∀ k, Seen S f (l k) (z k) O c d b

namespace Path
variable (x : Path S f l z O F a b c d)
include x

theorem sub (e : Fin m ↪o Fin n) : Path S f (l ∘ e) (z ∘ e) O (F ∘ e) a b c d :=
  ⟨x.ac,x.bd,x.first,x.last,x.colors,fun _ => x.cap _,fun _ => x.order _,
    fun _ => x.left _,fun _ => x.right _⟩

theorem reverse : Path S f l z O (fun k i => -F k i) d c b a := by
  refine ⟨x.bd.symm,x.ac.symm,x.last.symm,x.first.symm,x.colors.symm,?_,?_,
    fun k => (x.right k).swap, fun k => (x.left k).swap⟩
  · intro k i h
    apply x.cap k
    simp only [mem_insert,mem_singleton] at h ⊢
    tauto
  intro k
  exact ⟨neg_le_neg (x.order k).2.2,neg_le_neg (x.order k).2.1,neg_le_neg (x.order k).1⟩

theorem cb : c ≠ b := fun t => x.colors (congrArg _ t)
theorem ad : a ≠ d := fun t => x.colors (x.first.symm.trans ((congrArg _ t).trans x.last.symm))

end Path

end
end Voronoi.Arena
