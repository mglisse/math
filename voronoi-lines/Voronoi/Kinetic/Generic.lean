import Voronoi.Kinetic.Data

/-!
# A small change in the constants avoids simultaneous or multiple crossings
-/

namespace Voronoi.Kinetic

open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {P Q : Polynomial ℝ} {M : α → Polynomial ℝ} {i k l h : α} {j : Fin m}

theorem unique_constant (P Q : Polynomial ℝ) (t : ℝ) :
    ∀ᶠ u in cofinite, (P+C u).eval t ≠ Q.eval t := by
  refine eventually_cofinite.mpr ((Set.finite_singleton (Q.eval t-P.eval t)).subset ?_)
  intro x h
  simp at h
  exact Set.mem_singleton_iff.mpr (by linarith)

theorem avoid (P Q : Polynomial ℝ) {R : Polynomial ℝ} (h : R ≠ 0) :
    ∀ᶠ u in cofinite, ∀ t, (P+C u).eval t = Q.eval t → R.eval t ≠ 0 := by
  have E := (finite_setOf_isRoot h).eventually_all.mpr (fun t _ => unique_constant P Q t)
  exact E.mono fun _ e t eq root => e t root eq

theorem shift_degree (h : P.natDegree ≤ 3) (u : ℝ) : (P+C u).natDegree ≤ 3 :=
  (natDegree_add_le _ _).trans (max_le h (by simp))

theorem clean (p : P.natDegree ≤ 3) (q : Q.natDegree ≤ 3) :
    ∀ᶠ u in cofinite, Clean (P+C u) Q := by
  by_cases h : (derivative (P-Q) = 0) ∨ obstruction (P-Q) = 0
  · have H : P-Q = C ((P-Q).coeff 0) :=
      h.elim eq_C_of_derivative_eq_zero (obs_zero (natDegree_sub_le _ _ |>.trans (max_le p q)))
    filter_upwards [unique_constant P Q 0] with u e
    refine ⟨fun f => e (congrArg (fun T => T.eval 0) f),?_⟩
    intro t eq
    have d (x : ℝ) := congrArg (fun T : Polynomial ℝ => T.eval x) H
    have f := d 0
    have g := d t
    simp only [eval_sub,eval_C,eval_add] at f g e eq
    exact (e (by linarith)).elim
  push Not at h
  filter_upwards [unique_constant P Q 0,avoid P Q h.1,avoid P Q h.2] with u e f g
  refine ⟨fun v => e (v ▸ rfl),fun t E => ⟨?_,?_⟩⟩
  · have H := f _ E
    simpa [sub_eq_zero] using H
  intro F
  have H := obs_angle (shift_degree p u) q E F
  exact g t E (by simpa [obstruction] using H)

variable {S : Finset α}

/-- No two different unordered pairs tie at the same time. -/
structure Regular (M : α → Polynomial ℝ) (S : Finset α) : Prop where
  clean : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → Clean (M i) (M k)
  unique : ∀ i ∈ S, ∀ k ∈ S, ∀ l ∈ S, ∀ h ∈ S, ∀ t,
    i ≠ k → l ≠ h → (M i).eval t = (M k).eval t → (M l).eval t = (M h).eval t →
    i = l ∨ i = h

theorem Regular.add (G : Regular M S) {a : α} (d : a ∉ S)
    (F : ∀ k ∈ S, Clean (M a) (M k))
    (E : ∀ k ∈ S, ∀ l ∈ S, ∀ h ∈ S, l ≠ h → ∀ t, (M a).eval t = (M k).eval t →
      (M l).eval t ≠ (M h).eval t) : Regular M (insert a S) := by
  constructor
  · intro i hi k hk de
    rcases Finset.mem_insert.mp hi with rfl|u
    · exact F k ((Finset.mem_insert.mp hk).resolve_left de.symm)
    rcases Finset.mem_insert.mp hk with rfl|v
    · exact (F i u).symm
    exact G.clean i u k v de
  intro i hi k hk l hl h hh t ne D C B
  have H := G.unique
  simp only [Finset.mem_insert] at hi hk hl hh
  have e : ∀ k ∈ S, ∀ l ∈ S, ∀ h ∈ S, l ≠ h → (M a).eval t = (M k).eval t →
      (M l).eval t ≠ (M h).eval t := fun k y l u h v d => E k y l u h v d t
  have f : ∀ i ∈ S, ∀ k ∈ S, ∀ l ∈ S, ∀ h ∈ S, i ≠ k → l ≠ h →
      (M i).eval t = (M k).eval t → (M l).eval t = (M h).eval t →
      i = l ∨ i = h := fun _ h _ g _ m _ b => H _ h _ g _ m _ b t
  grind

end
end Voronoi.Kinetic
