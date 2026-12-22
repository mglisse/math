import Voronoi.Flips.Limit
import Voronoi.Flips.Marks

/-!
# Keep all strict ties under the skew perturbation
-/

namespace Voronoi.Flips

open Moving Kinetic Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}
variable {η : α → ℝ} {S : Finset α} {U₁ U₂ : Poles.Motion}

variable {G : ℝ → R3} {P : ℝ × Plane}

theorem scaled_cd (M : α → Poles.Motion) (η : α → ℝ) (i : α) :
    ContDiff ℝ 1 (fun w : ℝ × R3 => scaled (vary M η w.1) i w.1 w.2) := by
  unfold scaled Poles.Motion.proj Poles.Motion.sq Poles.Motion.x Poles.Motion.y vary
  fun_prop (disch := intro; positivity)

theorem delta_cd (M : α → Poles.Motion) (η : α → ℝ) (i j : α) :
    ContDiff ℝ 1 (fun w : ℝ × R3 => delta (vary M η w.1) i j w.1 w.2) :=
  (scaled_cd M η j).sub (scaled_cd M η i)

theorem zeros (η : α → ℝ) (f : Full (equations M i j k l) X)
    (z : equations M i j k l X = 0) :
    ∃ G : ℝ → R3, G 0 = X ∧ ContinuousAt G 0 ∧
      ∀ᶠ δ in 𝓝 (0:ℝ), system (vary M η δ) i j k l δ (G δ) = 0 := by
  let F (δ) := system (vary M η δ) i j k l δ
  have E : F 0 = equations M i j k l := by simp only [F,vary_zero,system_zero]
  have C : ContDiff ℝ 1 (fun w : ℝ × R3 => F w.1 w.2) :=
    (delta_cd M η i j).prodMk ((delta_cd M η i k).prodMk (delta_cd M η i l))
  obtain ⟨g,e,a,_⟩ := box_inverse (F:=F) (c:=0) (x:=X) (by rwa [E]) C.contDiffAt
  have zero : F 0 X = 0 := by rwa [E]
  rw [zero] at e a
  have c : ContinuousAt (fun z : ℝ × Z => g z.1 z.2) (0,0) := a.self_of_nhds.2
  have U : ContinuousAt (fun δ : ℝ => (δ,(0:Z))) 0 := by fun_prop
  exact ⟨fun δ => g δ 0,e,c.comp (f:=fun δ : ℝ => (δ,(0:Z))) (x:=0) U,
    (U.eventually a).mono fun _ h => h.1⟩

theorem delta_sign (M : α → Poles.Motion) (i j : α) (d : 0 < δ) (X : R3) :
    delta M i j δ X = (2/δ^2) *
      (((M i).line δ).score (stretch δ X) - ((M j).line δ).score (stretch δ X)) := by
  have e (i) : ‖((M i).line δ).residual (stretch δ X)‖^2 = δ^2*scaled M i δ X :=
    (M i).formula δ (X 2) (X 0,X 1)
  have f := e i
  have g := e j
  rw [Site.distance] at f g
  unfold delta
  field_simp
  linear_combination f - g

theorem wins (b : 0 < δ) (z : system M i j k l δ X = 0)
    (high : ∀ h, h ≠ i → h ≠ j → h ≠ k → h ≠ l → 0 < delta M i h δ X) :
    Exact (fun a => (M a).line δ) {i,j,k,l} (stretch δ X) := by
  have p : 0 < 2/δ^2 := by positivity
  have q (a : α) (r : delta M i a δ X = 0) :
      ((M a).line δ).score (stretch δ X) = ((M i).line δ).score (stretch δ X) := by
    rw [delta_sign M _ _ b,mul_eq_zero] at r
    exact (sub_eq_zero.mp (r.resolve_left p.ne')).symm
  simp only [system,Prod.mk_eq_zero] at z
  have top (h) (m : h ∈ ({i,j,k,l} : Finset α)) :
      ((M h).line δ).score (stretch δ X) = ((M i).line δ).score (stretch δ X) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · rfl
    · exact q _ z.1
    · exact q _ z.2.1
    · exact q _ z.2.2
  have low (h) (m : h ∉ ({i,j,k,l} : Finset α)) :
      ((M h).line δ).score (stretch δ X) < ((M i).line δ).score (stretch δ X) := by
    have d := high h (by aesop) (by aesop) (by aesop) (by aesop)
    rw [delta_sign M _ _ b] at d
    exact sub_pos.mp (pos_of_mul_pos_right d p.le)
  intro x
  constructor
  · intro hx y
    rw [top _ hx]
    by_cases v : y ∈ ({i,j,k,l} : Finset α)
    · exact (top y v).le
    exact (low y v).le
  intro u
  by_contra v
  exact (low x v).not_ge (u i)

variable [Fintype α]

theorem Marked.continueAt (h : Marked M P S) (η : α → ℝ) :
    ∃ G : ℝ → R3, G 0 = vec P.1 P.2 ∧ ContinuousAt G 0 ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), Exact (sites M η δ) S (stretch δ (G δ)) := by
  cases h with
  | @make i j k l t v o ij ik _ jk _ _ tie e d ne speed =>
    have H := noncol ij ik jk tie.self_of_nhds.1 tie.self_of_nhds.2
    have f := rank H o tie e ne speed
    have z : equations M i j k l (vec t (o t)) = 0 := by
      simp only [equations,gap_at,Prod.mk_eq_zero]
      exact ⟨tie.self_of_nhds.1,tie.self_of_nhds.2,e⟩
    obtain ⟨G,g,c,u⟩ := zeros η f z
    have C : ContinuousAt (fun δ => (δ,G δ)) 0 := continuousAt_id.prodMk c
    have above (x) : ∀ᶠ δ in 𝓝 (0:ℝ), x ≠ i → x ≠ j → x ≠ k → x ≠ l →
        0 < delta (vary M η δ) i x δ (G δ) := by
      by_cases a : x ≠ i ∧ x ≠ j ∧ x ≠ k ∧ x ≠ l
      · have d₀ : 0 < delta (vary M η 0) i x 0 (G 0) := by
          rw [g,vary_zero,delta_zero]
          exact d x a.1 a.2.1 a.2.2.1 a.2.2.2
        have h : ContinuousAt (fun δ => delta (vary M η δ) i x δ (G δ)) 0 :=
          (delta_cd M η i x).continuous.continuousAt.comp (f:=fun δ => (δ,G δ)) (x:=0) C
        exact (continuousAt_const.eventually_lt h d₀).mono fun _ d _ _ _ _ => d
      exact Eventually.of_forall fun _ p q a₁ b => (a ⟨p,q,a₁,b⟩).elim
    refine ⟨G,g,c,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (u.and (eventually_all.mpr above)).filter_mono nhdsWithin_le_nhds] with δ p h
    exact wins p h.1 h.2


end
end Voronoi.Flips
