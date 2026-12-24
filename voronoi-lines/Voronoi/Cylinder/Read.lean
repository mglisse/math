import Voronoi.Cylinder.Pole

/-!
# Reading a coded observation at the first contact
-/

namespace Voronoi.Cylinder

open Finset Exponent Departure Reach
open Axial (view)
open Nearest Height
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {Z : ι → R3} 
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {G : ι → ι → Prop} {u₀ v₀ : Fin n}

theorem Code.event {U₀ : Finset ι} (w₀ : Code V L O f S a b C.ε A B) (sub : U₀ ⊆ V) :
    Event U₀ L f O (2*S) (A/32) (C.D*B) a b := by
  obtain ⟨X,Q,w,g,code⟩ := w₀
  let β := Polar.slope f.N (X-Q)
  let W := ‖h f.N (X-Q)‖
  have pb : 0 < β := w.spot.pos
  have pc := w.spot.cap
  obtain ⟨r,t,x,p⟩ := w.spot.read.patch (by linarith only [C.tiny]) code
  have pt : 0 < t := by linarith only [p.low,w.spot.pos]
  have size : t ≤ 1 := by linarith only [p.high,pc,C.tiny]
  have pw : 0 < W := by unfold W; rw [p.size]; exact mul_pos p.pos pb
  have lower : W ≤ 2*(r*t) := by
    unfold W
    rw [p.size]
    linarith only [mul_le_mul_of_nonneg_left p.low p.pos.le]
  have upper : r*t ≤ W := by
    unfold W
    rw [p.size]
    exact mul_le_mul_of_nonneg_left p.high p.pos.le
  have gap : 100000000*C.ε ≤ cap := by
    unfold cap
    linarith only [C.small,C.pos]
  have scale : 1000000*(C.ε*W) ≤ cap*(r*t) := by
    linarith only [mul_le_mul_of_nonneg_left lower C.pos.le,
      mul_le_mul_of_nonneg_right gap (mul_pos p.pos pt).le,mul_pos C.pos (mul_pos p.pos pt)]
  have thin : |x| ≤ cap/1000000*t := by
    linarith only [p.strip,mul_le_mul_of_nonneg_left p.low C.pos.le,
      mul_le_mul_of_nonneg_right gap pt.le,mul_pos C.pos pt]
  have near : ‖(L a).residual X-r • f.V t x‖ ≤ 4*(C.ε*W) := by
    have d := w.spot.small a (.inl rfl)
    rw [dist_eq_norm,norm_sub_rev] at d
    rw [← p.atQuery,Site.residual,sub_sub_sub_cancel_left]
    exact d.trans (by change C.ε*W ≤ _; linarith only [mul_pos C.pos pw])
  have small₀ := small.trans tiny
  obtain ⟨s,u,ρ,y,e,pr,l,_⟩ := rebase p.pos pt size cap_pos
    (small₀.trans (by norm_num [tol])) (mul_pos C.pos pw).le scale thin near
  have ps : 0 < s := by linarith only [u.1,pt]
  have d := abs_real_inner_le_norm ((L a).residual X-r • f.V t x) f.T
  rw [inner_sub_left,e,real_inner_smul_left,real_inner_smul_left,f.VT,f.VT,f.normT,mul_one] at d
  rw [e] at near
  have b₀ : W ≤ 4*(ρ*s) ∧ ρ*s ≤ 2*W := by
    constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2,near,lower,upper,
      mul_le_mul_of_nonneg_right C.tiny pw.le,pw]
  have reach : W ≤ S := w.reach
  refine ⟨X,s,y,ρ,⟨⟨pr,l.trans (mul_le_mul_of_nonneg_right small₀ ps.le),e⟩,ps,?_,l,
    by linarith only [reach,b₀.2],w.first.trans (by linarith only [reach,pw]),
    w.last.trans (by linarith only [reach,pw]),?_,w.spot.tie⟩,?_,?_,fun _ m => w.strict _ (sub m)⟩
  · linarith only [u.2,p.high,pc,C.tiny]
  · have z : S*‖(L b).foot X-(L a).foot X‖ ≤ C.ε*W^2 := w.product
    linarith only [z,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pw.le b₀.1 2) C.pos.le,
      mul_le_mul_of_nonneg_right (epsilon C) (sq_nonneg (ρ*s)),mul_pos C.pos (sq_pos_of_pos (mul_pos pr ps))]
  · linarith only [g.1,p.low,u.1]
  · linarith only [u.2,p.high,g.2,w.spot.pos,mul_le_mul_of_nonneg_right C.long
      (pb.trans_le g.2).le]

end
end Voronoi.Cylinder
