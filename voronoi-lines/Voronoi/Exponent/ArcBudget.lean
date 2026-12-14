import Voronoi.Exponent.ArcSeparated
import Voronoi.Exponent.Axes

/-!
# Uniform choices for a separated graph near a short arc

The tolerance for the reference data and the list of arc parameters
use only the common bound K and the required number of samples.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β : Type*} {A : α → Site E} {B : β → Site E}
variable {s : Scale E} {g : Frame E} {O Q R U V M : E}
variable {K μ σ ξ ε η r d δ : ℝ} {a : ℕ → ℝ} {n : ℕ}

structure Budget (K μ σ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r ξ δ η ε d : ℝ) : Prop where
  big : 1 ≤ K
  pm : 0 < μ
  list : Samples n ξ δ (1/K) K r σ a
  limit : r ≤ 1
  target : δ ≤ ξ
  acc : Accuracy K ξ η ε 1
  width : 4*δ ≤ η
  tiny : η ≤ 1
  angle : 6*ε ≤ 2/K
  pe : 0 < ε
  plane : 2*d ≤ (1/K)*ε
  align : μ ≤ ξ
  grad : μ + K^2*r ≤ d

theorem budget_exists (n : ℕ) (big : 1 ≤ K) :
    ∃ (a : ℕ → ℝ) (μ σ r ξ δ η ε d : ℝ), Budget K μ σ n a r ξ δ η ε d := by
  have pk := zero_lt_one.trans_le big
  let ε := 1/(4*K)
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨η₀,p,h⟩ := accuracy big pe
  let η := min η₀ 1
  have pn : 0 < η := by unfold η; positivity
  obtain ⟨ξ,px,g⟩ := h η pn.le (min_le_left _ _) 1 zero_lt_one
  have acc := g ξ px.le le_rfl
  let δ := min ξ (η/4)
  have pd : 0 < δ := by unfold δ; positivity
  let d := (1/K)*ε/2
  have p := show 0 < d by unfold d; positivity
  let r := min 1 (d/2/K^2)
  have pr : 0 < r := by unfold r; positivity
  obtain ⟨a,σ,list⟩ := samples n px acc.tiny pd (one_div_pos.mpr pk) pk pr
  let μ := min ξ (d/2)
  have pm : 0 < μ := by unfold μ; positivity
  refine ⟨a,μ,σ,r,ξ,δ,η,ε,d,big,pm,list,min_le_left _ _,min_le_left _ _,acc,
    ?_,min_le_right _ _,?_,pe,?_,min_le_left _ _,?_⟩
  · linarith only [show δ ≤ η/4 from min_le_right _ _]
  · unfold ε
    field_simp
    norm_num
  · unfold d
    linarith
  · have e := (le_div_iff₀ (sq_pos_of_pos pk)).mp
      (show r ≤ d/2/K^2 from min_le_right _ _)
    linarith only [e,show μ ≤ d/2 from min_le_right _ _]

/-- Geometric input for one group before the choice of frame. R is
the reference residual vector and Q the reference gradient. M is
the unit normal separating both groups. -/
structure Base (s : Scale E) (O : E) (A : α → Site E) (Q R M : E)
    (K μ : ℝ) : Prop where
  depth : 1/K ≤ ‖R‖
  angle : 2/K ≤ |inner ℝ M (Frame.direction R)|
  bound : ∀ i, ‖s.v (A i)‖ ≤ K
  gradient : ∀ i, ‖s.Q (A i) O-Q‖ ≤ μ
  residual : ∀ i, ‖s.A (A i) O-R‖ ≤ μ
  skew : ∀ i j, i ≠ j → (A i).foot (s.physical O) ≠ (A j).foot (s.physical O)

theorem Base.reference (base : Base s O A Q R g.N K μ)
    (b : Budget K μ σ n a r ξ δ η ε d) :
    ∃ f : Frame E, Reference s g f O A Q K r ξ ε d := by
  have pk := zero_lt_one.trans_le b.big
  have p := (one_div_pos.mpr pk).trans_le base.depth
  have m : 0 < |inner ℝ (Frame.direction R) g.N| := by
    rw [real_inner_comm]
    exact (by positivity : 0 < (2:ℝ)/K).trans_le base.angle
  obtain ⟨f,w,v,eq,orient,dir,margin⟩ :=
    g.separated_axes (Frame.dir_unit p) g.normT g.TN m g.e
  refine ⟨f,⟨w,v,dir,?_⟩,orient,?_,base.bound,?_,?_,base.skew⟩
  · rw [g.normN,mul_one,real_inner_comm] at margin
    have e := (div_le_iff₀ pk).mp (base.angle.trans margin)
    linarith only [e]
  · rw [eq]
    exact b.angle.trans base.angle
  · intro i
    exact (add_le_add (base.gradient i) le_rfl).trans b.grad
  · intro i
    refine ⟨‖R‖,?_,?_⟩
    · have h := (div_le_iff₀ pk).mp base.depth
      rwa [mul_comm]
    · rw [eq,← Frame.dir_eq p]
      exact (base.residual i).trans b.align

end Voronoi.Exponent.Local
