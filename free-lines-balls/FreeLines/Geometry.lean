import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unoriented affine lines and point distances

Our chart contains all lines which are graphs over the first coordinate.
The function `residual` is polynomial in the chart and the center. Its sign
is that of the distance to the line minus one.
-/

noncomputable section
namespace FreeLines

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Line := AffineSubspace ℝ Space
abbrev Quad (α : Type*) := α × α × α × α
abbrev Chart := Quad ℝ

def point (x y z : ℝ) : Space := !₂[x,y,z]

def base (l : Chart) := point 0 l.1 l.2.2.1
def direction (l : Chart) := point 1 l.2.1 l.2.2.2

def graph (l : Chart) : Line :=
  AffineSubspace.mk' (base l) (ℝ ∙ direction l)

def eval (l : Chart) (x : ℝ) : Space :=
  point x (l.1 + l.2.1 * x) (l.2.2.1 + l.2.2.2 * x)

theorem graph_finrank (l : Chart) : Module.finrank ℝ (graph l).direction = 1 := by
  rw [graph, AffineSubspace.direction_mk']
  apply finrank_span_singleton
  intro h
  exact one_ne_zero (show (1 : ℝ) = 0 from congrArg (fun p : Space => p 0) h)

theorem mem_graph {l : Chart} {p : Space} : p ∈ graph l ↔ ∃ x, eval l x = p := by
  have e (x : ℝ) : eval l x = x • direction l + base l := by
    ext i
    fin_cases i
    · change x = x * 1 + 0
      ring
    · change l.1 + l.2.1 * x = x * l.2.1 + l.1
      ring
    · change l.2.2.1 + l.2.2.2 * x = x * l.2.2.2 + l.2.2.1
      ring
  simp only [graph, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton,
    e, eq_sub_iff_add_eq]

theorem eval_mem (l : Chart) (x : ℝ) : eval l x ∈ graph l := mem_graph.mpr ⟨x, rfl⟩

theorem graph_injective : Function.Injective graph := by
  intro l m h
  have he (x : ℝ) : eval m x = eval l x := by
    obtain ⟨y, hy⟩ := mem_graph.mp (h ▸ eval_mem l x : eval l x ∈ graph m)
    have : y = x := congrArg (fun p : Space => p 0) hy
    rwa [this] at hy
  have hy (x : ℝ) : m.1 + m.2.1*x = l.1 + l.2.1*x :=
    congrArg (fun p : Space => p 1) (he x)
  have hz (x : ℝ) : m.2.2.1 + m.2.2.2*x = l.2.2.1 + l.2.2.2*x :=
    congrArg (fun p : Space => p 2) (he x)
  exact Prod.ext (by linarith only [hy 0]) (Prod.ext (by linarith only [hy 0, hy 1])
    (Prod.ext (by linarith only [hz 0]) (by linarith only [hz 0, hz 1])))

def denominator (l : Chart) := 1 + l.2.1^2 + l.2.2.2^2

theorem denominator_pos (l : Chart) : 0 < denominator l := by
  unfold denominator
  linarith only [sq_nonneg l.2.1, sq_nonneg l.2.2.2]

def test (w v y z : ℝ) : ℝ :=
  y^2 + z^2 + (v*y - w*z)^2 - (1 + w^2 + v^2)

def residual (l : Chart) (p : Space) : ℝ :=
  test l.2.1 l.2.2.2 (l.1 + l.2.1*p 0 - p 1) (l.2.2.1 + l.2.2.2*p 0 - p 2)

private def offset (l : Chart) (p : Space) :=
  l.2.1 * (l.1 + l.2.1*p 0 - p 1) + l.2.2.2 * (l.2.2.1 + l.2.2.2*p 0 - p 2)

private theorem dist_identity (l : Chart) (p : Space) (x : ℝ) :
    denominator l * (dist p (eval l x)^2 - 1) =
      residual l p + (denominator l * (x - p 0) + offset l p)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  change denominator l * ((p 0 - x)^2 + (p 1 - (l.1 + l.2.1*x))^2 +
    (p 2 - (l.2.2.1 + l.2.2.2*x))^2 - 1) = _
  unfold denominator residual test offset
  ring

/-- The metric in this identity is Mathlib's Euclidean distance to a set. -/
theorem residual_eq (l : Chart) (p : Space) :
    residual l p = denominator l * (Metric.infDist p (graph l : Set Space)^2 - 1) := by
  let x := p 0 - offset l p / denominator l
  have hd := denominator_pos l
  have hx : denominator l * (x - p 0) + offset l p = 0 := by
    dsimp [x]
    rw [sub_right_comm, sub_self, zero_sub, mul_neg, mul_div_cancel₀ _ hd.ne', neg_add_cancel]
  have e := dist_identity l p x
  rw [hx, zero_pow (by decide : 2 ≠ 0), add_zero] at e
  have mem : eval l x ∈ (graph l : Set Space) := eval_mem l x
  have eq : Metric.infDist p (graph l : Set Space) = dist p (eval l x) := by
    apply le_antisymm (Metric.infDist_le_dist_of_mem mem)
    apply (Metric.le_infDist ⟨_, mem⟩).mpr
    intro q hq
    obtain ⟨y, rfl⟩ := mem_graph.mp hq
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    apply (sub_le_sub_iff_right (1 : ℝ)).mp
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [e, dist_identity]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [eq, e]

theorem residual_zero_iff (l : Chart) (p : Space) :
    residual l p = 0 ↔ Metric.infDist p (graph l : Set Space) = 1 := by
  rw [residual_eq, mul_eq_zero, or_iff_right (denominator_pos l).ne', sub_eq_zero,
    ← one_pow 2, sq_eq_sq₀ Metric.infDist_nonneg zero_le_one, one_pow]

theorem residual_pos_iff (l : Chart) (p : Space) :
    0 < residual l p ↔ 1 < Metric.infDist p (graph l : Set Space) := by
  rw [residual_eq, mul_pos_iff_of_pos_left (denominator_pos l), sub_pos,
    one_lt_sq_iff₀ Metric.infDist_nonneg]

end FreeLines
