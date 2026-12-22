import Voronoi.Switches.Height

/-!
# Which tilted lines can arrive between two consecutive samples?
-/

namespace Voronoi.Switches

open Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {L B : β → Site R3} {S T : Finset β} {p q : R3}
variable {P : α → Polynomial ℝ} {i k l : α} {j : Fin m}

/-- A competitor at a switch must meet the outgoing polynomial strictly
between the two samples. -/
def Meets (P : α → Polynomial ℝ) (i k : α) (a b : ℝ) :=
  k ≠ i ∧ ∃ z ∈ Ioo a b, (P i).eval z = (P k).eval z

variable (deg : ∀ i, (P i).natDegree ≤ 3)

include deg in
theorem allow (left : LeastAt P i a) (right : LeastAt P l b) (d : i ≠ l)
    (k : α) (ne : k ≠ i) (t R : ℝ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ p ∈ Icc a b ×ˢ Icc (-R) R,
      test (P i) t ε p.1 p.2 = 0 → test (P k) t ε p.1 p.2 = 0 →
      0 ≤ test (P l) t ε p.1 p.2 → Meets P i k a b := by
  refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
  intro p hp
  let f (i : α) (v : ℝ × (ℝ × ℝ)) := test (P i) t v.1 v.2.1 v.2.2
  have c (i) : Continuous (f i) := test_cont continuous_fst
    (continuous_snd.fst) (continuous_snd.snd)
  by_cases e : (P i).eval p.1 = (P k).eval p.1
  · have gt : a < p.1 := lt_of_le_of_ne hp.1.1 fun h => (left k ne).ne (h.symm ▸ e)
    by_cases h : p.1 = b
    · have lt : f l (0,p) < f i (0,p) := by
        simpa [f,test_zero (deg i),test_zero (deg l),h] using right i d
      filter_upwards [((c l).continuousAt (x:=(0,p))).eventually_lt (c i).continuousAt lt]
        with v g q _ u
      exact False.elim ((q ▸ (show test (P l) t v.1 v.2.1 v.2.2 <
        test (P i) t v.1 v.2.1 v.2.2 from g) : test (P l) t v.1 v.2.1 v.2.2 < 0).not_ge u)
    exact Eventually.of_forall fun _ _ _ _ =>
      ⟨ne,p.1,⟨gt,lt_of_le_of_ne hp.1.2 h⟩,e⟩
  have lt : f i (0,p) - f k (0,p) ≠ 0 := by
    simpa [f,test_zero (deg i),test_zero (deg k),sub_eq_zero] using e
  filter_upwards [((c i).sub (c k)).continuousAt.eventually_ne lt] with v g q h _
  exact False.elim (g (sub_eq_zero.mpr (q.trans h.symm)))

def Admissible (P : α → Polynomial ℝ) (i : α) (a b : ℝ) (x : Label m α) :=
  ∃ k, x = Sum.inr k ∧ Meets P i k a b

variable [Fintype α]

include deg in
theorem allowed (left : LeastAt P i a) (right : LeastAt P l b) (d : i ≠ l)
    (j : Fin m) (R : ℝ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), 0 < ε →
      ∀ p ∈ closedBox ε j.val R a b, Weak (family m P ε) (group j i) p →
      ∀ k ∈ winners (family m P ε) p, k ∉ group j i → Admissible P i a b k := by
  have all := eventually_all.mpr fun k : {k // k ≠ i} =>
    allow deg left right d k.val k.property (j.val+1/2) R
  filter_upwards [all] with ε g pe p hp w k hk ne
  obtain ⟨q,ti,e⟩ := weak_tests pe w
  have win := (exact_winners _ _).win hk (.inl j.castSucc)
  rw [family_left] at win
  rcases k with k|k
  · simp only [group,Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq,Sum.inl_ne_inr,
      or_false,not_or] at ne
    have r := other_axis (j:=j) pe ne.1 ne.2 (z:=p 2) (u:=ordinate ε p)
    rw [q] at r
    exact (r.not_ge win).elim
  · have nd : k ≠ i := fun h => ne (by simp [group,h])
    refine ⟨k,rfl,g ⟨k,nd⟩ (p 2,ordinate ε p) ⟨hp.2.2,hp.2.1⟩ ti ?_ (e l)⟩
    have tk := test_identity (P:=P k) (t:=j.val) (ε:=ε) (z:=p 2) (u:=ordinate ε p)
    rw [q] at tk
    have h := le_antisymm (w (.inl j.castSucc) (by simp [group]) (.inr k))
      ((exact_winners _ _).win hk _)
    rw [family_left,family_extra] at h
    rw [h,sub_self,mul_zero] at tk
    exact (mul_eq_zero.mp tk.symm).resolve_left pe.ne'

end
end Voronoi.Switches
