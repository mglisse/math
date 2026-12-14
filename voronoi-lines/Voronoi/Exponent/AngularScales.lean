import Voronoi.Exponent.AngularFlow

/-! # Uniform scale choices in the angular graph test -/

namespace Voronoi.Exponent.Angular

open Set

/-- All six constants are independent of the graph and its geometry.
C bounds height variation, K is the factor in (15) and M the enlargement
factor for the common height box. ε is the tolerance at selected points. -/
structure Tune (C K M ε δ α : ℝ) : Prop where
  one : 1 ≤ C
  blocking : 4*C ≤ K
  margin : C*K < M
  pos : 0 < ε
  small : K*ε ≤ η
  loose : 2*ε ≤ δ
  witness : ε*M*M ≤ δ
  narrow : δ*M*M ≤ α
  thin : α ≤ η
  travel : 10000*α*M*M ≤ 1

variable {C K M ε δ α : ℝ}

theorem tune (C : ℝ) (one : 1 ≤ C) :
    ∃ K M δ α ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → Tune C K M ε δ α := by
  let K := 4*C
  let M := 2*C*K
  have pc : 0 < C := by linarith
  have pk : 0 < K := by unfold K; positivity
  have pm : 0 < M := by unfold M; positivity
  have pe : 0 < η := by norm_num [η]
  let α := min η (1 / (10000*M*M))
  have pa : 0 < α := lt_min pe (by positivity)
  let δ := α/(M*M)
  have pd : 0 < δ := by unfold δ; positivity
  refine ⟨K,M,δ,α,min (η/K) (min (δ/2) (δ/(M*M))),by positivity,?_⟩
  intro ε pos he
  rw [le_min_iff,le_min_iff] at he
  refine ⟨one,le_rfl,?_,pos,?_,?_,?_,?_,min_le_left _ _,?_⟩
  · unfold M
    linarith only [mul_pos pc pk]
  · linarith only [(le_div_iff₀ pk).mp he.1]
  · linarith only [he.2.1]
  · linarith only [(le_div_iff₀ (mul_pos pm pm)).mp he.2.2]
  · unfold δ
    rw [mul_assoc,div_mul_cancel₀ _ (mul_pos pm pm).ne']
  · have le : α ≤ 1/(10000*M*M) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 10000*M*M)).mp le]

namespace Tune

variable (h : Tune C K M ε δ α)
include h

theorem kbig : 1 ≤ K := by linarith only [h.one,h.blocking]
theorem pc : 0 < C := by linarith only [h.one]
theorem pk : 0 < K := by linarith only [h.kbig]

theorem mbig : 1 < M := by
  linarith only [h.margin,one_le_mul_of_one_le_of_one_le h.one h.kbig]

theorem pm : 0 < M := zero_lt_one.trans h.mbig

theorem pd : 0 < δ := by linarith only [h.loose,h.pos]

theorem tiny : ε ≤ η :=
  (le_mul_of_one_le_left h.pos.le h.kbig).trans h.small

theorem looser : ε ≤ δ := by linarith only [h.loose,h.pos]

theorem box {H : ℝ} (pH : 0 < H) : Scales (H/M) (M*H) δ α := by
  have pm := h.pm
  have hm : 1 ≤ M*M := one_le_mul_of_one_le_of_one_le h.mbig.le h.mbig.le
  refine ⟨div_pos pH pm,?_,h.pd,?_,h.thin,?_,?_⟩
  · rw [div_le_iff₀ pm]
    linarith only [mul_le_mul_of_nonneg_right hm pH.le]
  · linarith only [h.narrow,mul_le_mul_of_nonneg_left hm h.pd.le]
  · rw [← mul_div_assoc,le_div_iff₀ pm]
    linarith only [mul_le_mul_of_nonneg_right h.narrow pH.le]
  · rw [le_div_iff₀ pm]
    linarith only [mul_le_mul_of_nonneg_right h.travel pH.le]

theorem interior {H J R : ℝ} (pH : 0 < H) (pR : 0 < R)
    (low : H ≤ K*J) (high : J ≤ K*H) (lo : J ≤ C*R) (hi : R ≤ C*J) :
    R ∈ Ioo (H/M) (M*H) := by
  constructor
  · rw [div_lt_iff₀ h.pm]
    linarith only [low,mul_le_mul_of_nonneg_left lo h.pk.le,
      mul_lt_mul_of_pos_right h.margin pR]
  · linarith only [hi,mul_le_mul_of_nonneg_left high h.pc.le,
      mul_lt_mul_of_pos_right h.margin pH]

theorem scale {H R t : ℝ} (pH : 0 < H) (pt : 0 < t) (inside : R < M*H) :
    ε*R*t ≤ δ*(H/M)*t := by
  apply mul_le_mul_of_nonneg_right _ pt.le
  rw [← mul_div_assoc,le_div_iff₀ h.pm]
  linarith only [mul_le_mul_of_nonneg_right h.witness pH.le,
    mul_lt_mul_of_pos_right inside (mul_pos h.pos h.pm)]

end Tune

end Voronoi.Exponent.Angular
