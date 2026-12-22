import Voronoi.Kinetic.Gap

/-!
# All row comparisons are simple, with different roots for different events
-/

namespace Voronoi.Kinetic

open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {P Q : Polynomial ℝ} {M : α → Polynomial ℝ} {i k l h : α} {j : Fin m}

/-- The extra angular test separates two rows using the same red pair. -/
structure Stable (M : α → Polynomial ℝ) (m : ℕ) (ε t : ℝ) : Prop where
  right : ∀ i, 0 < Xr (M i) ε t
  simple : ∀ (j : Fin m) (i k), i ≠ k → cross (M i) (M k) j.val ε t = 0 →
    speed (M i) (M k) j.val ε t ≠ 0
  split : ∀ (j j' : Fin m) (i k), i ≠ k → cross (M i) (M k) j.val ε t = 0 →
    apart (M i) (M k) j.val j'.val ε t ≠ 0
  diff : ∀ (j j' : Fin m) (i k l h), i ≠ k → l ≠ h → i ≠ l → i ≠ h →
    cross (M i) (M k) j.val ε t = 0 → cross (M l) (M h) j'.val ε t ≠ 0

variable [Fintype α]

theorem near_imp {F G : ℝ × ℝ → ℝ} (f : Continuous F) (g : Continuous G)
    {t : ℝ} (H : F (0,t) = 0 → G (0,t) ≠ 0) :
    ∀ᶠ w in 𝓝 ((0:ℝ),t), F w = 0 → G w ≠ 0 := by
  by_cases e : F (0,t) = 0
  · exact (g.continuousAt.eventually_ne (H e)).mono fun _ d _ => d
  exact (f.continuousAt.eventually_ne e).mono fun _ d s => (d s).elim

theorem Regular.stable (H : Regular M Finset.univ) (deg : ∀ i, (M i).natDegree ≤ 3)
    (m : ℕ) (t : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (0,t), Stable M m w.1 w.2 := by
  let F (i k) (j : Fin m) (w : ℝ × ℝ) := cross (M i) (M k) j.val w.1 w.2
  have ct (i k j) : Continuous (F i k j) := (smooth _ _ _).continuous
  have R (i) : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,t), 0 < Xr (M i) w.1 w.2 := by
    have r : Continuous (fun w : ℝ × ℝ => Xr (M i) w.1 w.2) := by unfold Xr dx; fun_prop
    exact continuousAt_const.eventually_lt r.continuousAt (by simp [Xr])
  have eq (i k j) : F i k j (0,t) = 0 → (M i).eval t = (M k).eval t := by
    simp [F,cross_zero (deg i) (deg k),sub_eq_zero]
  have S (j i k) : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,t), i ≠ k → F i k j w = 0 →
      speed (M i) (M k) j.val w.1 w.2 ≠ 0 := by
    by_cases D : i = k
    · exact Eventually.of_forall fun _ a => (a D).elim
    have u := H.clean i (Finset.mem_univ _) k (Finset.mem_univ _) D
    refine (near_imp (ct i k j) (speed_ct _ _ _) ?_).mono fun _ e _ => e
    intro e
    rw [speed_zero (deg _) (deg _)]
    exact sub_ne_zero.mpr (u.2 t (eq _ _ _ e)).1
  have A (j j' : Fin m) (i k) : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,t), i ≠ k → F i k j w = 0 →
      apart (M i) (M k) j.val j'.val w.1 w.2 ≠ 0 := by
    by_cases D : i = k
    · exact Eventually.of_forall fun _ a => (a D).elim
    have u := H.clean i (Finset.mem_univ _) k (Finset.mem_univ _) D
    have c : Continuous (fun w : ℝ × ℝ => apart (M i) (M k) j.val j'.val w.1 w.2) := by
      unfold apart rot angle Xr dy dx
      fun_prop
    refine (near_imp (ct i k j) c ?_).mono fun _ e _ => e
    intro e
    rw [apart_zero]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (u.2 t (eq _ _ _ e)).2)
  have D (j j' i k l h) : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,t),
      i ≠ k → l ≠ h → i ≠ l → i ≠ h → F i k j w = 0 → F l h j' w ≠ 0 := by
    by_cases ok : i ≠ k ∧ l ≠ h ∧ i ≠ l ∧ i ≠ h
    · obtain ⟨d,e,f,g⟩ := ok
      refine (near_imp (ct i k j) (ct l h j') ?_).mono fun _ z _ _ _ _ => z
      intro v u
      exact (H.unique i (Finset.mem_univ _) k (Finset.mem_univ _) l (Finset.mem_univ _)
        h (Finset.mem_univ _) t d e (eq _ _ _ v) (eq _ _ _ u)).elim f g
    exact Eventually.of_forall fun _ d e f g => (ok ⟨d,e,f,g⟩).elim
  have s := eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr (S j i)
  have a := eventually_all.mpr fun j => eventually_all.mpr fun k =>
    eventually_all.mpr fun i => eventually_all.mpr (A j k i)
  have d := eventually_all.mpr fun j => eventually_all.mpr fun k =>
    eventually_all.mpr fun i => eventually_all.mpr fun h =>
    eventually_all.mpr fun l => eventually_all.mpr (D j k i h l)
  filter_upwards [eventually_all.mpr R,s,a,d] with _ U V W X
  exact ⟨U,V,W,X⟩

omit [Fintype α] in
theorem Stable.row (s : Stable M m ε t) (e : 0 < ε)
    {j' : Fin m} (d : i ≠ k) (g : l ≠ h)
    (u : cross (M i) (M k) j.val ε t = 0) (v : cross (M l) (M h) j'.val ε t = 0) :
    j = j' ∧ (i = l ∨ i = h) := by
  have f : i = l ∨ i = h := by by_contra! p; exact s.diff j j' i k l h d g p.1 p.2 u v
  have b : cross (M k) (M i) j.val ε t = 0 := by rw [cross_self,u,neg_zero]
  have a : k = l ∨ k = h := by by_contra! p; exact s.diff j j' k i l h d.symm g p.1 p.2 b v
  have q : cross (M i) (M k) j'.val ε t = 0 := by
    rcases (show (i = l ∧ k = h) ∨ (i = h ∧ k = l) from by grind) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact v
    rw [cross_self,v,neg_zero]
  have z := separate (M i) (M k) j.val j'.val ε t
  rw [u,q,sub_zero] at z
  have r := (mul_eq_zero.mp z.symm).resolve_right (s.split j j' i k d u)
  have p := sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left e.ne')
  exact ⟨Fin.ext (Nat.cast_injective p),f⟩

end
end Voronoi.Kinetic
