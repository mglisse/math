import Voronoi.Moving.Branch

/-!
# A small perturbation of affine motion gives skew lines
-/

namespace Voronoi.Flips

open Moving Kinetic Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}
variable {η : α → ℝ} {S : Finset α} {U₁ U₂ : Poles.Motion}

/-- Change one coordinate of the initial position and the other
coordinate of the velocity, using the same scalar for both. -/
def vary (M : α → Poles.Motion) (η : α → ℝ) (δ : ℝ) (i : α) : Poles.Motion where
  a := (M i).a + δ*η i
  b := (M i).b
  c := (M i).c
  d := (M i).d + δ*η i

@[simp] theorem vary_zero (M : α → Poles.Motion) (η : α → ℝ) : vary M η 0 = M := by
  funext i
  simp [vary]

def sites (M : α → Poles.Motion) (η : α → ℝ) (δ : ℝ) (i : α) :=
  (vary M η δ i).line δ

def sep (U V : Poles.Motion) :=
  (U.a-V.a)*(U.d-V.d)-(U.c-V.c)*(U.b-V.b)

theorem avoids (n : c ≠ 0) : ∀ᶠ δ in 𝓝[>] (0:ℝ), a + δ*(b+δ*c) ≠ 0 := by
  by_cases h : a = 0
  · have L : ∀ᶠ δ in 𝓝[>] (0:ℝ), b+δ*c ≠ 0 := by
      by_cases g : b = 0
      · filter_upwards [self_mem_nhdsWithin] with δ p
        rw [g,zero_add]
        exact mul_ne_zero (show 0 < δ from p).ne' n
      exact ((show ContinuousAt (fun δ => b+δ*c) (0:ℝ) by fun_prop).eventually_ne
        (by simpa)).filter_mono nhdsWithin_le_nhds
    filter_upwards [L,self_mem_nhdsWithin] with δ z p
    rw [h,zero_add]
    exact mul_ne_zero (show 0 < δ from p).ne' z
  exact ((show ContinuousAt (fun δ => a+δ*(b+δ*c)) (0:ℝ) by fun_prop).eventually_ne
    (by simpa)).filter_mono nhdsWithin_le_nhds

theorem separates (M : α → Poles.Motion) (e : Function.Injective η) (h : i ≠ j) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), sep (vary M η δ i) (vary M η δ j) ≠ 0 := by
  filter_upwards [avoids (a:=sep (M i) (M j))
    (b:=(η i-η j)*((M i).a-(M j).a+((M i).d-(M j).d)))
    (pow_ne_zero 2 (sub_ne_zero.mpr (e.ne h)))] with δ p
  convert p using 2
  simp only [sep,vary]
  ring

theorem on_line (U : Poles.Motion) (δ t : ℝ) :
    ∃ z, (U.line δ).atStation t = pt (δ*U.x z) (δ*U.y z) z := by
  have E := foot_mem (Q:=pt (δ*U.a) (δ*U.c) 0) (V:=pt (δ*U.b) (δ*U.d) 1)
    (by intro h; exact one_ne_zero (congrArg (fun p : R3 => p 2) h)) ((U.line δ).atStation t)
  change ∃ z, (U.line δ).foot ((U.line δ).atStation t) = _ at E
  obtain ⟨z,h⟩ := E
  rw [Site.foot,Site.station_at] at h
  refine ⟨z,h.trans ?_⟩
  ext i
  fin_cases i <;> simp [Poles.Motion.x,Poles.Motion.y] <;> ring

theorem disjoint (h : sep U₁ U₂ ≠ 0) (d : 0 < δ) (t s : ℝ) :
    (U₁.line δ).atStation t ≠ (U₂.line δ).atStation s := by
  obtain ⟨u,r⟩ := on_line U₁ δ t
  obtain ⟨v,q⟩ := on_line U₂ δ s
  rw [r,q]
  intro e
  have a : u = v := congrArg (fun p : R3 => p 2) e
  subst v
  have X := mul_left_cancel₀ d.ne' (show δ*U₁.x u = δ*U₂.x u from
    congrArg (fun p : R3 => p 0) e)
  have Y := mul_left_cancel₀ d.ne' (show δ*U₁.y u = δ*U₂.y u from
    congrArg (fun p : R3 => p 1) e)
  apply h
  unfold sep
  unfold Poles.Motion.x at X
  unfold Poles.Motion.y at Y
  linear_combination (U₁.d-U₂.d)*X - (U₁.b-U₂.b)*Y

theorem direction (U : Poles.Motion) (δ : ℝ) :
    0 < (U.line δ).u 2 ∧
    (U.line δ).u 0 = (U.line δ).u 2 * (δ*U.b) ∧
    (U.line δ).u 1 = (U.line δ).u 2 * (δ*U.d) := by
  have v : pt (δ*U.b) (δ*U.d) 1 ≠ 0 :=
    fun h => one_ne_zero (congrArg (fun p : R3 => p 2) h)
  simp [Poles.Motion.line,through,NormedSpace.normalize,norm_pos_iff,v]

theorem angle (h : sep U₁ U₂ ≠ 0) (d : 0 < δ) :
    -1 < ⟪(U₁.line δ).u,(U₂.line δ).u⟫ ∧ ⟪(U₁.line δ).u,(U₂.line δ).u⟫ < 1 := by
  obtain ⟨p,x,y⟩ := direction U₁ δ
  obtain ⟨q,a,b⟩ := direction U₂ δ
  have n : (U₁.line δ).u ≠ (U₂.line δ).u := by
    intro e
    rw [e,a] at x
    rw [e,b] at y
    have l := mul_left_cancel₀ d.ne' (mul_left_cancel₀ q.ne' x)
    have r := mul_left_cancel₀ d.ne' (mul_left_cancel₀ q.ne' y)
    exact h (by simp [sep,l,r])
  have m : (U₁.line δ).u ≠ -(U₂.line δ).u := by
    intro e
    rw [e,PiLp.neg_apply] at p
    linarith
  have u := sq_pos_of_pos (norm_sub_pos_iff.mpr n)
  have v := sq_pos_of_pos (norm_sub_pos_iff.mpr m)
  rw [norm_sub_sq_real,Site.unit,Site.unit] at u
  rw [sub_neg_eq_add,norm_add_sq_real,Site.unit,Site.unit] at v
  constructor <;> linarith only [u,v]

theorem skew [Fintype α] (M : α → Poles.Motion) (e : Function.Injective η) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Skew (sites M η δ) := by
  have h (i j) : ∀ᶠ δ in 𝓝[>] (0:ℝ), i ≠ j → sep (vary M η δ i) (vary M η δ j) ≠ 0 := by
    by_cases g : i ≠ j
    · exact (separates M e g).mono fun _ d _ => d
    exact Eventually.of_forall fun _ u => (g u).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i),
    self_mem_nhdsWithin] with δ g p
  have b : 0 < δ := p
  exact ⟨fun i j n => disjoint (g i j n) b,fun i j n => angle (g i j n) b⟩


end
end Voronoi.Flips
