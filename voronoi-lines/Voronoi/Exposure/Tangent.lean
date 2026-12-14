import Voronoi.Exposure.Normal

/-!
# Displacing a tied pair in a prescribed tangent direction
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Fan

variable {N : R3}

def respond (B : α → Site R3) (i j : α) (x N : R3) (t : ℝ) (v : R3) :=
  correct B i j N (x+t • v)

/-- In an initially tangent direction, the correction is quadratic
in the displacement. This formula extends to t = 0. -/
def direction (L : α → Site R3) (i j : α) (x N : R3) (t : ℝ) (v : R3) :=
  v + (-2*t*square L i j v / denom L i j N (x+t • v)) • N

@[simp] theorem direction_zero (L : α → Site R3) (i j : α) (x N v : R3) :
    direction L i j x N 0 v = v := by simp [direction]

theorem Base.form (g : Base L i j x N) (t : ℝ) (u : inner ℝ (grad L i j x) v = 0) :
    respond L i j x N t v = x+t • direction L i j x N t v := by
  rw [respond,correct,shift,g.tie,u,direction,smul_add,smul_smul,add_assoc]
  simp only [zero_add,mul_zero]
  congr 3
  ring

theorem Base.cont (g : Base L i j x N) (v : R3) :
    ContinuousAt (fun q : ℝ × R3 => denom L i j N (x+q.1 • q.2)) (0,v) ∧
    denom L i j N (x + (0:ℝ) • v) ≠ 0 := by
  refine ⟨?_,by simpa using g.pos.ne'⟩
  unfold denom disc gap grad Site.score Site.foot Site.atStation Site.station
  fun_prop

theorem Base.derivative (g : Base L i j x N) (v : R3) :
    ContinuousAt (fun q : ℝ × R3 => direction L i j x N q.1 q.2) (0,v) := by
  unfold direction
  apply ContinuousAt.add continuousAt_snd
  apply ContinuousAt.smul _ continuousAt_const
  apply ContinuousAt.div _ (g.cont v).1 (g.cont v).2
  unfold square
  fun_prop

theorem Base.approach (g : Base L i j x N) (v : R3) :
    Tendsto (fun q : ℝ × R3 => respond L i j x N q.1 q.2) (𝓝 (0,v)) (𝓝 x) := by
  have b : ContinuousAt (fun q : ℝ × R3 => respond L i j x N q.1 q.2) (0,v) := by
    unfold respond correct
    apply ContinuousAt.add (by fun_prop)
    apply ContinuousAt.smul _ continuousAt_const
    apply ContinuousAt.div _ (g.cont v).1 (g.cont v).2
    unfold gap Site.score Site.station
    fun_prop
  have h := b.tendsto
  change Tendsto _ _ (𝓝 (correct L i j N (x+(0:ℝ) • v))) at h
  rwa [zero_smul,add_zero,g.id] at h

/-- Either a comparison was strict already, or the prescribed
derivative is positive. Both cases give strict victory for nearby
tangent directions and all sufficiently small positive steps. -/
theorem Base.better (g : Base L i j x N) (weak : (L k).score x ≤ (L i).score x)
    (gain : (L k).score x = (L i).score x → 0 < inner ℝ (grad L i k x) v) :
    ∀ᶠ q : ℝ × R3 in 𝓝 (0,v), 0 < q.1 → inner ℝ (grad L i j x) q.2 = 0 →
      (L k).score (respond L i j x N q.1 q.2) < (L i).score (respond L i j x N q.1 q.2) := by
  rcases weak.eq_or_lt with h|h
  · let f := fun q : ℝ × R3 => direction L i j x N q.1 q.2
    have d : ContinuousAt f (0,v) := g.derivative v
    let a := fun q : ℝ × R3 => inner ℝ (grad L i k x) (f q) + q.1*square L i k (f q)
    have c : ContinuousAt a (0,v) := by unfold a square; fun_prop
    have b : 0 < a (0,v) := by simpa [a,f] using gain h
    filter_upwards [c.eventually_const_lt b] with q z p u
    rw [← sub_pos,← gap,g.form _ u,shift,show gap L i k x = 0 from sub_eq_zero.mpr h.symm]
    exact (mul_pos p z).trans_eq (by unfold a f; ring)
  · have c : ∀ᶠ y in 𝓝 x, (L k).score y < (L i).score y :=
      ((score_cont _).continuousAt.eventually_lt (score_cont _).continuousAt h)
    exact ((g.approach v).eventually c).mono fun _ q _ _ => q

end
end Voronoi.Exposure
