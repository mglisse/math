import Voronoi.RaySteps.Graph
import Voronoi.BeamRows.Test

/-!
# Control of displacements along a walk without radius comparisons
-/

namespace Voronoi.OpenRays

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays RaySteps TiltedLevel CenterSlice
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}
variable {C δ : ℝ} {Y : Z → R3} {W₀ : R3}
variable {r s : Fin (S.k+2)}

theorem scale (p : Rays T V E L U w ε) (m : e ∈ E) (x : 0 < i.val) (o : Bool) :
    w i e o ≤ 2*chordSize T i e := by
  let k : Fin n := ⟨0,x.trans i.isLt⟩
  have a := p.lens m m (a:=false) rfl (show k < i from x)
  have h := (a.span (by linarith only [p.tiny])).2
  refine le_trans ?_ h
  cases o
  · exact le_add_of_nonneg_right a.last.pos.le
  exact le_add_of_nonneg_left a.first.pos.le

theorem walk (p : Rays T V E L U w ε) (g : Walk V E x k y)
    (gap : i.val+k < j.val) (o : Bool) :
    Approx (side U o) (contact T j y o-contact T i x false) (w j y o) (1/10000) ∧
    100000*chordSize T i x ≤ w j y o := by
  induction g generalizing j o with
  | start m =>
    have u := p.approx false _ m _ m rfl _ _ (show i < j from gap) false o
    have d := p.small false _ m _ m rfl _ _ (show i < j from gap) o
    have h := mul_le_mul_of_nonneg_right p.tiny u.pos.le
    exact ⟨⟨u.pos,by linarith only [u.near,h,u.pos]⟩,by linarith only [d,h,u.pos]⟩
  | @next k y z a t same m ih =>
    let l : Fin n := ⟨i.val+k+1,lt_trans gap j.isLt⟩
    have low : i.val+k < l.val := Nat.lt_succ_self _
    have high : l < j := gap
    have u := p.approx a _ t.last _ m same _ _ high false o
    have d := p.small a _ t.last _ m same _ _ high o
    have h := mul_le_mul_of_nonneg_right p.tiny u.pos.le
    obtain ⟨v,r⟩ := ih low false
    have q := scale p t.last (show 0 < l.val from Nat.zero_lt_succ _) false
    refine ⟨⟨u.pos,?_⟩,by linarith only [r,q,d,h,u.pos]⟩
    have n := v.size (side_unit p.unit false) (by norm_num)
    have s := norm_sub_le_norm_sub_add_norm_sub (contact T j z o-contact T i x false)
      (contact T j z o-contact T l y false) (w j z o • side U o)
    rw [sub_sub_sub_cancel_left] at s
    linarith only [s,u.near,n,q,d,h,u.pos]

end
end Voronoi.OpenRays
