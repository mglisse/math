import Voronoi.Rate.Polar

/-!
# Codes at each step shared by the graph
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent Exponent.Nearest

namespace Forward

open Series Count

variable {q l b : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ u v M R D : ℝ} {w : Finset S.label → ℝ} {γ : Type}

/-- All edges have a common attribute at each step, but the
attribute can change arbitrarily from step to step. -/
structure Record (A : Series S w b K) (G : TestGraph S q)
    (attr : Finset S.label → S.label → S.label → γ) where
  take : Fin b → G.edge → Finset S.label
  inside : ∀ t e, take t e ∈ A.part t
  hit : ∀ t e, S.Hit (take t e) (G.x e) (G.y e)
  same : ∀ t e y, attr (take t e) (G.x e) (G.y e) =
    attr (take t y) (G.x y) (G.y y)

theorem code [Fintype γ] (A : Series S w b K) (pb : 0 < b)
    (attr : Finset S.label → S.label → S.label → γ)
    {F : S.label → S.label → Prop}
    (test : ∀ (G : TestGraph S q),
      (∀ e, F (G.x e) (G.y e)) → Record A G attr → G.Outcome) :
    Sparse univ (fun x y => F x y ∧ A.record x y) q (price γ b) := by
  refine Sample.by_roles (S:=S) ?_ ?_
  · intro x y g
    obtain ⟨i,_,h⟩ := g.2 ⟨0,pb⟩
    exact h.ne_color
  intro r s diff
  let T (c : Fin b → γ) (x y : S.label) :=
    S.color x = r ∧ S.color y = s ∧ F x y ∧
    ∀ t, ∃ i ∈ A.part t, S.Hit i x y ∧ attr i x y = c t
  refine Sparse.finite T (by simp) ?_ ?_
  · rintro x y ⟨l,u,g,h⟩
    choose i m p using h
    exact ⟨fun t => attr (i t) x y,l,u,g,fun t => ⟨_,m t,p t,rfl⟩⟩
  intro c
  refine TestGraph.sparse diff (fun _ _ h => ⟨h.1,h.2.1⟩) ?_
  intro G h
  choose i m p a using fun t e => (h e).2.2.2 t
  exact test G (fun e => (h e).2.2.1)
    ⟨i,m,p,fun t e y => (a t e).trans (a t y).symm⟩

noncomputable def room (M R D : ℝ) := M*R*(2*D*D)

structure Window (A : Series S w (m+1+2) K) (M R : ℝ)
    (k : Fin (m+1)) (l r : ℝ) : Prop where
  pos : 0 < l
  nonempty : l ≤ r
  low : ∀ x ∈ A.part 0, R*w x ≤ l
  high : ∀ x ∈ A.part (Fin.last (m+1+1)), R*(M*r) ≤ w x
  within : ∀ i ∈ A.part (middle k), w i ∈ Icc l r

theorem window (A : Series S w (m+1+2) (room M R D))
    (pm : 1 ≤ M) (pr : 1 ≤ R) (pd : 1 ≤ D)
    (pos : ∀ i ∈ S.M, 0 < w i) (C : Finset ℝ) (size : C.card ≤ m) :
    ∃ (k : Fin (m+1)) (l r : ℝ), Window A M R k l r ∧ Safe C D l (2*(M*r)) := by
  have p := zero_lt_one.trans_le pd
  have m' := zero_lt_one.trans_le pm
  have r' := zero_lt_one.trans_le pr
  obtain ⟨L,U,a,le,gap,bd⟩ := A.bounds pos
  have up (j) := (a j).trans_le (le j)
  let lo (j : Fin (m+1)) := L (middle j) / D
  let hi (j : Fin (m+1)) := D*(2*(M*U (middle j)))
  have spans : Spans univ lo hi m := by
    refine Spans.of_ordered (by simp) ?_
    intro i _ j _ e
    unfold lo hi
    rw [lt_div_iff₀ p]
    have h := gap (show middle i < middle j from Nat.succ_lt_succ e)
    refine lt_of_le_of_lt ?_ h
    unfold room
    convert le_mul_of_one_le_left (show 0 ≤ M*(2*D*D)*U (middle i) by
      have := up (middle i); positivity) pr using 1 <;> ring
  have h : C.card + (∅ : Finset ℕ).card < (univ : Finset (Fin (m+1))).card :=
    by simpa using size.trans_lt spans.many
  obtain ⟨k,_,free,_⟩ := Local.select_run (P:=fun _ _ => True) h spans.disj (by simp)
  have f : M*R ≤ room M R D := le_mul_of_one_le_right (mul_pos m' r').le
    (one_le_mul_of_one_le_of_one_le (by linarith) pd)
  refine ⟨k,_,_,⟨a _,le _,?_,?_,bd _⟩,?_⟩
  · intro i hi
    have d := gap (show (0:Fin (m+1+2)) < middle k from Nat.succ_pos _)
    exact (mul_le_mul (le_trans (le_mul_of_one_le_left r'.le pm) f) (bd _ _ hi).2
      (pos i (A.sub _ hi)).le ((mul_pos m' r').le.trans f)).trans d.le
  · intro i hi
    have d := gap (show middle k < Fin.last (m+1+1) from Nat.succ_lt_succ k.isLt)
    rw [← mul_assoc,mul_comm R]
    exact (mul_le_mul_of_nonneg_right f (up _).le).trans (d.le.trans (bd _ _ hi).1)
  · intro t ht z hz d
    exact free z ⟨(div_le_iff₀ p).mpr (ht.1.trans (by rw [mul_comm]; exact d.le)),
      d.ge.trans (mul_le_mul_of_nonneg_left ht.2 p.le)⟩ hz

end Forward


end Voronoi.Rate
