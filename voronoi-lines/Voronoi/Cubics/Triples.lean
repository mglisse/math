import Voronoi.Cubics.Vertical
import Voronoi.Cubics.Window
import Voronoi.Cubics.Persistence

/-!
# Three exact winners on every adjacent vertical bisector
-/

namespace Voronoi.Cubics

open Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n : ℕ} {a b c d t u v w x y z r R ε : ℝ}

abbrev Label (m : ℕ) (α : Type) := Fin (m+1) ⊕ α

def family (m : ℕ) (P : α → Polynomial ℝ) (ε : ℝ) : Label m α → Site R3 :=
  Sum.elim (fun k => axis (ε^2*k.val)) (fun i => tilted (P i) ε)

def group (j : Fin m) (i : α) : Finset (Label m α) :=
  {Sum.inl j.castSucc, Sum.inl j.succ, Sum.inr i}

variable {P : α → Polynomial ℝ} {i k : α} {j : Fin m} {p : R3}

theorem axis_ne (j : Fin m) : j.castSucc ≠ j.succ :=
  fun e => (Nat.ne_of_lt j.val.lt_succ_self) (congrArg Fin.val e)

theorem group_eq {l : Fin m} :
    group j i = group l k → j = l ∧ i = k := by
  intro e
  have left : Sum.inl j.castSucc ∈ group l k := e ▸ (by simp [group])
  have right : Sum.inl l.castSucc ∈ group j i := e.symm ▸ (by simp [group])
  have endp : Sum.inr i ∈ group l k := e ▸ (by simp [group])
  simp only [group, Finset.mem_insert, Finset.mem_singleton,
    Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,or_false,false_or] at left right endp
  refine ⟨?_,endp⟩
  rcases left with eq|eq
  · exact Fin.ext (congrArg (@Fin.val (m+1)) eq)
  rcases right with k|k
  · exact Fin.ext (congrArg (@Fin.val (m+1)) k.symm)
  have f : j.val = l.val+1 := congrArg Fin.val eq
  have g : l.val = j.val+1 := congrArg Fin.val k
  omega

theorem family_left :
    family m P ε (.inl j.castSucc) = axis (ε^2*j.val) := rfl

theorem family_right :
    family m P ε (.inl j.succ) = axis (ε^2*(j.val+1)) := by
  simp [family]

theorem family_extra : family m P ε (.inr i) = tilted (P i) ε := rfl

theorem exact_at (pe : 0 < ε) (hu : u ∈ Icc (-R) R)
    (win : Slice P (j.val+1/2) ε R z i)
    (root : test (P i) (j.val+1/2) ε z u = 0) :
    Exact (family m P ε) (group j i) (point ε (j.val+1/2) z u) := by
  let L := family m P ε
  let X := point ε (j.val+1/2) z u
  let a : Label m α := Sum.inl j.castSucc
  have tie (l) (hl : l ∈ group j i) : (L a).score X = (L l).score X := by
    simp only [group,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · rfl
    · dsimp only [L,a]
      rw [family_left, family_right,axis_tie pe]
      rfl
    · change (axis (ε^2*j.val)).score (point _ _ _ _) =
        (tilted (P i) ε).score (point _ _ _ _)
      have h := test_identity (ε:=ε) (t:=j.val) (P:=P i) (z:=z) (u:=u)
      rw [root] at h
      linarith
  refine Exact.of_ties ⟨a,by simp [a,group]⟩
    (fun l hl v hv => (tie l hl).symm.trans (tie v hv)) ?_
  intro l hl k hk
  change (L k).score X < (L l).score X
  rw [← tie l hl]
  cases k with
  | inl k =>
    have h : k ≠ j.castSucc ∧ k ≠ j.succ := by simpa [group] using hk
    exact other_axis pe h.1 h.2
  | inr k =>
    have ne : k ≠ i := by simpa [group] using hk
    have d := win k ne u hu
    rw [root] at d
    have e := (mul_pos pe d)
    rw [← test_identity] at e
    exact sub_pos.mp (pos_of_mul_pos_right e (by norm_num))

theorem sharp_at (pe : 0 < ε)
    (l : ∀ p : R3, (axis (ε^2*j.val)).foot p ≠ (tilted (P i) ε).foot p)
    (r : ∀ p : R3, (axis (ε^2*(j.val+1))).foot p ≠ (tilted (P i) ε).foot p)
    (h : Exact (family m P ε) (group j i) p) :
    Triple (family m P ε) (group j i) p := by
  have d : Sum.inl (β:=α) j.castSucc ≠ Sum.inl j.succ :=
    fun e => axis_ne _ (Sum.inl.inj e)
  have enough := triple_of_pair (k:=Sum.inr i) h.tied (by simp [group]) (by simp [group])
    (by simp [group]) d (by simp) (by simp)
  convert enough ?_ ?_ using 1
  · ext a
    simp [group]
  · intro k hk ne
    simp only [group,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact (ne rfl).elim
    · rw [family_left,family_right]
      exact feet_axes pe
    · exact l _
  · intro k hk ne
    simp only [group,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · rw [family_left,family_right]
      exact (feet_axes pe).symm
    · exact (ne rfl).elim
    · rw [family_right]
      exact r _

end
end Voronoi.Cubics
