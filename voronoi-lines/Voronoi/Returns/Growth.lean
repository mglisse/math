import Voronoi.Returns.Station
import Voronoi.Stations.Band

/-!
# Seeing the change of a repeated pair at a single endpoint
-/

namespace Voronoi.Returns

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset S.label} {a t h w g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

open Stations
variable {b : Frame R3} {e : Bool}

/-- Unlike the diameter of the whole later mark, the length of the
repeated chord alone detects a large turn, independently of pressure order. -/
theorem long (p : Measurements S a t) (u : S.Hit i x y) (v : S.Hit j x y)
    (near : ‖S.Q j x-S.Q i x‖ ≤ S.d i)
    (far : 10000000000000000*S.d i ≤ ‖S.Q j y-S.Q j x‖) :
    Large (S.r i) (S.r j) (t i) ‖normal S i x-normal S j x‖ := by
  rcases le_total (1000000*S.r i) (S.r j) with l|l
  · exact .inl l
  have g : a i*S.d i ≤ S.d i := by
    obtain ⟨z,mz,w,mw,h⟩ := (p.band _ u.mem).1
    rw [one_mul] at h
    have d := Height.h_bound (S.L z).unit (S.Q i w-S.Q i z)
    rw [projected] at d
    exact h.trans (d.trans (Aspect.span u.mem mz mw))
  have a₀ := p.pa _ u.mem
  have d := mul_le_mul_of_nonneg_left near a₀.le
  have z₀ : S.r j/S.r i*‖S.Q i y-S.Q i x‖ ≤ 1000000*S.d i :=
    mul_le_mul ((div_le_iff₀ (S.positive_r _ u.mem)).mpr l)
      (Aspect.span u.mem u.left u.right) (norm_nonneg _) (by norm_num)
  have f : 1000000000000000*t i ≤ S.r j*‖normal S i x-normal S j x‖ := by
    apply le_of_mul_le_mul_right _ a₀
    linarith only [station p u v,z₀,d,g,far,p.size _ u.mem,S.positive_d _ u.mem]
  have k := mul_le_mul_of_nonneg_right l (norm_nonneg (normal S i x-normal S j x))
  exact .inr ⟨by linarith only [f,k],by linarith only [f,p.pt _ u.mem]⟩

/-- Fix one sign at each contact using the winning lines of that mark. -/
def Predicts (S : Sample R3 χ) (b : Frame R3) (t : Finset S.label → ℝ)
    (i : Finset S.label) (x : S.label) (e : Bool) : Prop :=
  ∀ j ∈ S.M, x ∈ j → 10*‖S.Q j x-S.Q i x‖ ≤ S.d i →
    Large (S.r i) (S.r j) (t i) ‖normal S i x-normal S j x‖ →
    Turn S i j x (Angular.axes b e) (t i)

theorem signs (g : Group S c J a t) (small : 1000*c ≤ 1) (cap : Caps S b)
    (mi : i ∈ S.M) (mx : x ∈ i) : ∃ e, Predicts S b t i x e := by
  obtain ⟨W,f⟩ := Stations.probe g small mi x mi mx
  refine ⟨sense b ((S.L x).residual W),?_⟩
  intro j mj hx n h
  exact (self_link mi mx).compare f cap g mj hx n h (.inr ⟨rfl,le_rfl⟩)

theorem rising (p : Measurements S a t) (u : S.Hit i x y) (v : S.Hit j x y)
    (f : Predicts S b t i x e) (g : Predicts S b t j x e)
    (near : 10*‖S.Q j x-S.Q i x‖ ≤ S.d i)
    (far : 10000000000000000*S.d i ≤ ‖S.Q j y-S.Q j x‖) :
    S.r i < 1000000*S.r j ∧ Turn S i j x (Angular.axes b e) (t i) := by
  have q := f _ v.mem v.left near
    (long p u v (by linarith only [near,norm_nonneg (S.Q j x-S.Q i x)]) far)
  refine ⟨lt_of_not_ge (fun h => ?_),q⟩
  have l : 10*‖S.Q i x-S.Q j x‖ ≤ S.d j := by
    rw [norm_sub_rev]
    linarith only [near,far,Aspect.span v.mem v.left v.right,S.positive_d _ u.mem]
  have z := g _ u.mem u.left l (.inl h)
  exact (q.strict (S.positive_r _ u.mem) (p.pt _ u.mem)).not_ge
    (z.strict (S.positive_r _ v.mem) (p.pt _ v.mem)).le

end
end Voronoi.Returns
