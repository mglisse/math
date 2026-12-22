import Voronoi.Kinetic.Generic

/-!
# Preparing a strict cubic word with simple isolated crossings
-/

namespace Voronoi.Kinetic

open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {P Q : Polynomial ℝ} {M : α → Polynomial ℝ} {i k l h : α} {j : Fin m}

variable {S : Finset α} {z : β → ℝ} {w : β → α}

theorem Regular.step (G : Regular M S) {a : α} (d : a ∉ S)
    (deg : ∀ i, (M i).natDegree ≤ 3) :
    ∀ᶠ u in cofinite, Regular (Function.update M a (M a+C u)) (insert a S) := by
  have E : ∀ᶠ u in cofinite, ∀ k ∈ S, ∀ l ∈ S, ∀ h ∈ S, l ≠ h →
      ∀ t, (M a+C u).eval t = (M k).eval t → (M l).eval t ≠ (M h).eval t := by
    refine S.eventually_all.mpr fun k _ => S.eventually_all.mpr fun l q =>
      S.eventually_all.mpr fun h r => ?_
    by_cases D : l = h
    · exact Eventually.of_forall fun _ f => (f D).elim
    have H := sub_ne_zero.mpr (G.clean l q h r D).1
    filter_upwards [avoid (M a) (M k) H] with u A _ t eq
    simpa [sub_eq_zero] using A t eq
  filter_upwards [E,S.eventually_all.mpr (fun k _ => Kinetic.clean (deg a) (deg k))] with u e f
  let L := Function.update M a (M a+C u)
  have old (k) (hk : k ∈ S) : L k = M k := Function.update_of_ne (by rintro rfl; contradiction) _ _
  have orig : Regular L S := by
    constructor
    · intro i hi k hk d
      rw [old i hi,old k hk]
      exact G.clean i hi k hk d
    intro i hi k hk l hl h hh t ne D
    rw [old i hi,old k hk,old l hl,old h hh]
    exact G.unique i hi k hk l hl h hh t ne D
  have A : L a = M a+C u := Function.update_self _ _ _
  refine orig.add d ?_ ?_
  · intro k hk
    rw [A,old k hk]
    exact f k hk
  intro k hk l hl h hh D t
  rw [A,old k hk,old l hl,old h hh]
  exact e k hk l hl h hh D t

structure Winners (M : α → Polynomial ℝ) (z : β → ℝ) (w : β → α) : Prop where
  degree : ∀ i, (M i).natDegree ≤ 3
  wins : ∀ s i, i ≠ w s → (M (w s)).eval (z s) < (M i).eval (z s)

variable [Fintype α] [Fintype β]

theorem Winners.slide (H : Winners M z w) (a : α) :
    ∀ᶠ u in 𝓝 (0:ℝ), Winners (Function.update M a (M a+C u)) z w := by
  let F (u) := Function.update M a (M a+C u)
  have c (i) (t : ℝ) : Continuous (fun u => (F u i).eval t) := by
    by_cases h : i = a
    · simp [F,h]; fun_prop
    simp [F,h]
    exact continuous_const
  have zero : F 0 = M := by simp [F]
  have e (s) (i) : ∀ᶠ u in 𝓝 (0:ℝ), i ≠ w s → (F u (w s)).eval (z s) < (F u i).eval (z s) := by
    by_cases h : i = w s
    · exact Eventually.of_forall fun _ d => (d h).elim
    have d := H.wins s i h
    rw [← zero] at d
    exact ((c _ _).continuousAt.eventually_lt (c _ _).continuousAt d).mono fun _ f _ => f
  filter_upwards [eventually_all.mpr fun s => eventually_all.mpr (e s)] with u h
  refine ⟨fun i => ?_,h⟩
  by_cases d : i = a
  · rw [d,Function.update_self]
    exact shift_degree (H.degree _) _
  rw [Function.update_of_ne d]
  exact H.degree _

theorem Winners.perturb (H : Winners M z w) (S : Finset α) :
    ∃ L, Winners L z w ∧ Regular L S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨M,H,by constructor <;> simp⟩
  | @insert a S d ih =>
    obtain ⟨L,h,g⟩ := ih
    obtain ⟨u,F,G⟩ := ((h.slide a).filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)) |>.and
      ((g.step d h.degree).filter_mono (nhdsNE_le_cofinite 0))).exists
    exact ⟨_,F,G⟩

end
end Voronoi.Kinetic
