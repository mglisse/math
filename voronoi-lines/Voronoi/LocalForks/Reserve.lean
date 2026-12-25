import Voronoi.LocalForks.Patches

/-!
# Reserving one neighbor on a common sublist
-/

namespace Voronoi.LocalForks

open Finset Endpoint Timeline AngularCount Medians Reach Departure
open scoped Classical
noncomputable section

variable {α γ : Type} {E V : Finset (γ × γ)} {L : γ → α} {M k n m : ℕ}
variable {s : Bool} {A B C D : γ × γ} {X : Fin n → α → ℝ}
variable {R : Fin n → γ × γ → γ × γ → Prop}

def Keeps (E : Finset (γ × γ)) (L : γ → α) (s : Bool)
    (R : Fin n → γ × γ → γ × γ → Prop) (t : Fin m ↪o Fin n) (C : γ × γ) :=
  ∃ A ∈ E, side (!s) A = side (!s) C ∧ L (side s A) ≠ L (side s C) ∧ ∀ i, R (t i) A C

def cost (M n m : ℕ) := M+M*(2*n^m)

theorem reserve [Fintype γ] (a : Multiplicity E L M) (l : m+m ≤ n)
    (total : ∀ i, ∀ C ∈ E, ∀ D ∈ E, side (!s) C = side (!s) D → R i C D ∨ R i D C)
    (test : ∀ t : Fin m ↪o Fin n, ∀ V ⊆ E, (∀ C ∈ V, Keeps E L s R t C) → Cheap V M) :
    Cheap E (cost M n m) := by
  let has (C : γ × γ) := ∃ t : Fin m ↪o Fin n, Keeps E L s R t C
  refine ContactOrder.two_parts (fun C => ¬has C) ?_ ?_
  · intro V u r
    refine a.single u (!s) ?_
    intro C v D w g
    rw [Bool.not_not]
    by_contra z
    have q : Usually 0 (fun i => R i C D ∨ R i D C) := by
      have p (i) := total i _ (u v) _ (u w) g
      simp [Usually,p]
    rcases often_or q (q:=m) (by omega) with ⟨t,f⟩|⟨t,f⟩
    · exact r _ w ⟨t,C,u v,g,z,f⟩
    exact r _ v ⟨t,D,u w,g.symm,Ne.symm z,f⟩
  intro V u r
  rcases V.eq_empty_or_nonempty with z|⟨c,hc⟩
  · subst V
    intro w
    simp
  have y (C) (h : C ∈ V) := not_not.mp (r C h)
  letI : Nonempty (Fin m ↪o Fin n) := ⟨(not_not.mp (r c hc)).choose⟩
  choose! t k using y
  refine ContactOrder.finite_code (fun C i => t C i) (by simp) ?_
  rintro H h ⟨A,p⟩ g
  apply test (t A) H (h.trans u)
  intro C q
  rw [show t A = t C by exact DFunLike.ext _ _ fun i => congrFun (g _ p _ q) i]
  exact k C (h q)

end
end Voronoi.LocalForks
