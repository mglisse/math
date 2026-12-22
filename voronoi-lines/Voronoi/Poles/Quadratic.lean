import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Small quadratic maps on a square are contractions
-/

namespace Voronoi.Poles

open Set Filter
open scoped Classical Topology
noncomputable section

variable {α β γ ι τ ρ : Type} {k m n : ℕ}
variable {a b c d t u v w x y z r R S T U V W ε η : ℝ}

abbrev XY := ℝ × ℝ

def move (p h : XY) (t : ℝ) : XY := (p.1+t*h.1,p.2+t*h.2)

/-- Affine and quadratic identities restricted to lines. -/
def Lin (f : XY → ℝ) : Prop :=
  ∀ p h, ∃ d : ℝ, ∀ t, f (move p h t) = f p+t*d

def Quad (f : XY → ℝ) : Prop :=
  ∀ p h t, f (move p h t) - f (move p h (-t)) =
    t * (f (move p h 1) - f (move p h (-1)))

variable {f g : XY → ℝ}

theorem Lin.fst : Lin Prod.fst := fun _ h => ⟨h.1,fun _ => rfl⟩
theorem Lin.snd : Lin Prod.snd := fun _ h => ⟨h.2,fun _ => rfl⟩
theorem Lin.const (a : ℝ) : Lin (fun _ => a) := fun _ _ => ⟨0,fun _ => by ring⟩

theorem Lin.add (u : Lin f) (v : Lin g) : Lin (fun p => f p + g p) := by
  intro p h
  obtain ⟨c,hc⟩ := u p h
  obtain ⟨d,hd⟩ := v p h
  exact ⟨c+d,fun t => by simp only [hc,hd]; ring⟩

theorem Lin.smul (a : ℝ) (u : Lin f) : Lin (fun p => a * f p) := by
  intro p h
  obtain ⟨c,hc⟩ := u p h
  exact ⟨a*c,fun t => by simp only [hc]; ring⟩

theorem Lin.quad (u : Lin f) : Quad f := by
  intro p h t
  obtain ⟨c,hc⟩ := u p h
  simp only [hc]
  ring

theorem Lin.sq (u : Lin f) : Quad (fun p => (f p)^2) := by
  intro p h t
  obtain ⟨c,hc⟩ := u p h
  simp only [hc]
  ring

theorem Quad.smul (a : ℝ) (u : Quad f) : Quad (fun p => a*f p) := by
  intro p h t
  linear_combination a * u p h t

theorem Quad.add (u : Quad f) (v : Quad g) : Quad (fun p => f p + g p) := by
  intro p h t
  linear_combination u p h t + v p h t

theorem Quad.sub (u : Quad f) (v : Quad g) : Quad (fun p => f p - g p) := by
  intro p h t
  linear_combination u p h t - v p h t

theorem norm_iff {p : XY} : ‖p‖ ≤ a ↔ |p.1| ≤ a ∧ |p.2| ≤ a := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]

theorem move_le {p h : XY} (hp : ‖p‖ ≤ 1) (hh : ‖h‖ ≤ 1) (ht : |t| ≤ 1) :
    ‖move p h t‖ ≤ 2 := by
  have H (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a+t*b| ≤ 2 := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul]
    linarith only [ha,mul_le_mul ht hb (abs_nonneg _) zero_le_one]
  rw [norm_iff] at hp hh ⊢
  exact ⟨H _ _ hp.1 hh.1,H _ _ hp.2 hh.2⟩

theorem Quad.lip (u : Quad f) (small : ∀ p, ‖p‖ ≤ 2 → |f p| ≤ 1/2)
    {x y : XY} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    dist (f x) (f y) ≤ (1/2)*dist x y := by
  by_cases e : x = y
  · simp [e]
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr e
  let p : XY := (2:ℝ)⁻¹ • (x+y)
  let h : XY := d⁻¹ • (x-y)
  have hp : ‖p‖ ≤ 1 := by
    unfold p
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith only [norm_add_le x y,hx,hy]
  have hh : ‖h‖ ≤ 1 := by
    unfold h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm,inv_mul_cancel₀ hd.ne']
  have a : move p h (d/2) = x := by
    ext <;> simp only [move,p,h,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> field_simp <;> ring
  have b : move p h (-(d/2)) = y := by
    ext <;> simp only [move,p,h,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> field_simp <;> ring
  have H := u p h (d/2)
  rw [a,b] at H
  have h1 := small _ (move_le hp hh (show |(1:ℝ)| ≤ 1 by norm_num))
  have h2 := small _ (move_le hp hh (show |(-1:ℝ)| ≤ 1 by norm_num))
  rw [Real.dist_eq,H,abs_mul,abs_of_pos (show 0 < d/2 by positivity)]
  have he := (abs_sub _ _).trans (add_le_add h1 h2)
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by unfold d; linarith)

end
end Voronoi.Poles
