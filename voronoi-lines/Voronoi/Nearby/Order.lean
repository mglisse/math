import Voronoi.Nearby.Growth

/-!
# On-axis tests and the isolated case
-/

namespace Voronoi.Nearby

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β ι κ : Type} {n m k b q : ℕ}
variable {f g : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}
variable {A J c₁ c₂ ρ ζ γ θ : ℝ} {a s l : Finset S.label}
variable {P : Angles χ} {F : Finset (Finset S.label)}

/-- The test depends only on the height gap and the chart, with
no hypothesis on the distances between contacts. -/
def HeightTest (C H K γ : ℝ) (b : ℕ) (f : ℕ → ℕ) :=
  ∀ (q : ℕ) (S : Sample R3 χ), SmallDiameter H S → SomeSmall S γ →
    ∀ (N : R3) (t : ℝ), Axis S N C → CloseAxis S N t → t ≤ 1/100 →
    ∀ D : Series S (S.Z N) b K, Sparse univ D.record q (f (levels S.n))

/-- The two inequalities discard different explanations for a record
of large diameter with insufficient increase in height. -/
def Isolated (A H γ K ρ : ℝ) (S : Sample R3 χ) :=
  Cluster A H γ S ∧ Alone (4*K) ρ S

namespace Tuning
variable (p : Tuning P A H B K c M γ ρ)
include p

theorem height_cost {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (V : Motion χ)
    (pv : Λ (V.price V.need)) (pz : Λ P.labels) :
    ∃ b f, Λ f ∧ HeightTest (χ:=χ) (spanC B) H K γ b f := by
  obtain ⟨k,pk,step⟩ := Flags.length_exists (P.atQ 0) (by norm_num : (1:ℝ) < 9)
  let n := V.need
  let m := P.b*k
  refine ⟨2*Flags.count n m,_,Costs.add (Costs.mul (Costs.constant (m^n)) pv) (Costs.mul (Costs.constant n) pz),?_⟩
  intro q S sm small N t z close tiny D
  have data := ByAxis.data (P.atQ q) z p.big sm p.wide p.cap close tiny small p.cut p.gap p.enough
  exact (flags V P D data (by norm_num) le_rfl pk le_rfl step).mono fun _ _ h => ⟨trivial,h⟩

theorem height (V : Motion χ) :
    ∃ b f, Slow f ∧ HeightTest (χ:=χ) (spanC B) H K γ b f := 
  height_cost p V (V.slow _) P.slow

theorem pair_growth (w : Cluster A H γ S)
    (z : Axis S N (spanC B)) (a : CloseAxis S N δ)
    (pd : 0 < δ) (tiny : δ ≤ 1/100) (low : 4*δ ≤ ρ)
    (hi : i ∈ S.M) (hj : j ∈ S.M)
    (separate : ¬(‖S.X i‖ ≤ 4*K*‖S.X j‖ ∧ ‖S.X j‖ ≤ 4*K*‖S.X i‖ ∧
      S.d i ≤ ρ*S.d j ∧ ‖view S i-view S j‖ ≤ ρ*aperture S j))
    (advance : max (4*K) (1/ρ)*S.d i < S.d j) : K*S.Z N i < S.Z N j := by
  have x := w.good _ hi
  have y := w.good _ hj
  have growth : 4*K*S.d i < S.d j := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_max_left _ _) x.pd.le) advance
  have small : S.d i ≤ ρ*S.d j := by
    have d := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) x.pd.le) advance
    rw [one_div,inv_mul_eq_div] at d
    exact (div_le_iff₀' p.pos).mp d.le
  by_contra! h
  have u : S.Z N i < 2*S.Z N j := by
    by_contra! e
    have t := z.grow a tiny w.foot (le_refl 2) (by linarith only [p.cut,p.pg]) hj hi e
    linarith only [t,growth,mul_le_mul_of_nonneg_right p.gap x.pd.le,x.pd]
  have first : ‖S.X i‖ ≤ 4*K*‖S.X j‖ := by
    linarith only [level_hi w.toWindow p.big p.high z hi,u,level_le z j,
      mul_le_mul_of_nonneg_right p.gap y.length.le,y.length]
  have second : ‖S.X j‖ ≤ 4*K*‖S.X i‖ := by
    linarith only [level_hi w.toWindow p.big p.high z hj,h,
      mul_le_mul_of_nonneg_left (level_le z i) p.pk.le,mul_pos p.pk x.length]
  have order : aperture S i ≤ aperture S j := by
    apply le_of_mul_le_mul_left _ y.length
    linarith only [mul_le_mul_of_nonneg_right second x.ap.le,
      congrArg (fun r => 4*K*r) x.spread,growth,y.spread]
  apply separate
  refine ⟨first,second,small,?_⟩
  have r := norm_sub_le_norm_sub_add_norm_sub (view S i) N (view S j)
  rw [norm_sub_rev N] at r
  linarith only [r,near_view x z (a i hi),near_view y z (a j hj),
    mul_le_mul_of_nonneg_left order pd.le,mul_le_mul_of_nonneg_right low y.ap.le]

theorem isolated_growth (w : Isolated A H γ K ρ S)
    (z : Axis S N (spanC B)) (a : CloseAxis S N δ)
    (pd : 0 < δ) (tiny : δ ≤ 1/100) (low : 4*δ ≤ ρ)
    (hi : i ∈ S.M) (hj : j ∈ S.M)
    (advance : max (4*K) (1/ρ)*S.d i < S.d j) : K*S.Z N i < S.Z N j := by
  refine p.pair_growth w.1 z a pd tiny low hi hj ?_ advance
  exact fun h => w.2 _ hj ⟨i,hi,h⟩

theorem isolated_near (V : Motion χ) (pd : 0 < δ) (tiny : δ ≤ 1/100)
    (low : 4*δ ≤ ρ) :
    Repeated (χ:=χ) (fun S => Isolated A H γ K ρ S ∧ ByAxis (spanC B) H δ S) := by
  obtain ⟨b,f,s,t⟩ := p.height V
  refine ⟨max (4*K) (1/ρ),b,f,s,?_⟩
  rintro q S ⟨w,sm,N,z,a⟩ D
  let W : Series S (S.Z N) b K :=
    ⟨D.part,D.sub,D.full,fun _ _ lt _ hi _ hj =>
      p.isolated_growth w z a pd tiny low (D.sub _ hi) (D.sub _ hj) (D.gaps lt _ hi _ hj)⟩
  exact t q S sm w.1.foot N δ z a tiny W

end Tuning

end
end Voronoi.Nearby
