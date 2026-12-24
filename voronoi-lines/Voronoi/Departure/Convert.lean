import Voronoi.Departure.Look

/-!
# Reading the two contacts in a common frame
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

open Nearest Height Book
variable {B : Book ι n} {u : Fin n} {U : ι → ι → ℝ}
variable {x₀ y₀ D θ β y : ℝ} {S : ι → Site R3}
variable {C : Gauge}

def width (C : Gauge) (N X Q : R3) := 1000000000000000000000*C.ε*‖h N (X-Q)‖

theorem Look.contact (v : Look V B.L B.Z B.f.N a b C.ε X Q)
    (code : ‖Polar.ray B.f.N (X-Q)-B.f.T‖ < C.ε)
    (atStep : Polar.slope B.f.N (X-Q) ∈ Set.Icc x₀ y₀)
    (fixed : ∀ t, B.gain t = 1)
    (lo : B.lo u = x₀/32) (hi : B.hi u = C.D*y₀) (win : i = a ∨ i = b) :
    ∃ t x r, B.Contact u i X (width C B.f.N X Q) t x r := by
  obtain ⟨r,t,x,p⟩ := v.spot.read.patch (by linarith only [C.tiny]) code
  let β := Polar.slope B.f.N (X-Q)
  have pb : 0 < β := v.pos
  have pt : 0 < t := by linarith only [p.low,v.pos]
  have size : t ≤ 1 := by linarith only [p.high,v.cap,C.tiny]
  have pw := mul_pos C.pos (mul_pos p.pos pb)
  have pw' := mul_pos C.pos (show 0 < ‖h B.f.N (X-Q)‖ by rw [p.size]; exact mul_pos p.pos v.pos)
  have pos : 0 ≤ width C B.f.N X Q := by unfold width; linarith only [pw']
  have m := mul_le_mul_of_nonneg_right C.small pb.le
  have n := mul_le_mul_of_nonneg_left p.low accurate.le
  have scale : 1000000*width C B.f.N X Q ≤ accuracy*(r*t) := by
    rw [width,p.size]
    linarith only [mul_le_mul_of_nonneg_left m p.pos.le,mul_le_mul_of_nonneg_left n p.pos.le,pw]
  have thin : |x| ≤ accuracy/1000000*t := by
    linarith only [p.strip,m,n,mul_pos C.pos pb]
  have near : ‖(B.L i).residual X-r • B.f.V t x‖ ≤ 4*width C B.f.N X Q := by
    have d := v.small i win
    rw [dist_eq_norm,norm_sub_rev] at d
    rw [← p.atQuery,Site.residual,sub_sub_sub_cancel_left,width]
    linarith only [d,pw']
  obtain ⟨s,a,ρ,y,e,pr,l,z⟩ := rebase p.pos pt size accurate
    (tiny.trans (by norm_num [tol])) pos scale thin near
  have ps : 0 ≤ s := by linarith only [a.1,pt]
  refine ⟨s,y,ρ,⟨pr,l.trans (mul_le_mul_of_nonneg_right tiny ps),e⟩,l,?_,?_,?_,?_⟩
  · rw [lo]
    linarith only [atStep.1,p.low,a.1]
  · rw [hi]
    linarith only [a.2,p.high,atStep.2,v.pos,mul_le_mul_of_nonneg_right C.long
      (v.pos.trans_le atStep.2).le]
  · linarith only [z,pos]
  · rw [fixed,mul_one,width,← dist_eq_norm]
    linarith only [v.anchor i win,pw']

theorem Look.visit (v : Look V B.L B.Z B.f.N a b C.ε (B.X u a b) Q)
    (code : ‖Polar.ray B.f.N (B.X u a b-Q)-B.f.T‖ < C.ε)
    (atStep : Polar.slope B.f.N (B.X u a b-Q) ∈ Set.Icc x₀ y₀)
    (lo : B.lo u = x₀/32) (hi : B.hi u = C.D*y₀)
    (fixed : ∀ t, B.gain t = 1)
    (w : B.width u a b = width C B.f.N (B.X u a b) Q)
    (sub : ∀ ⦃i⦄, i ∈ B.V → B.route.label i ≠ B.route.label a →
      B.route.label i ≠ B.route.label b → i ∈ V) : B.Visit u a b := by
  have pw := mul_pos C.pos ((div_pos_iff_of_pos_right v.height).mp v.pos)
  refine ⟨?_,?_,?_,?_,?_,v.tie,fun _ e l r => v.strict _ (sub e l r)
    (fun h => l (congrArg B.route.label h)) (fun h => r (congrArg B.route.label h))⟩
  · rw [w,width]
    linarith only [pw]
  · have close (i : ι) (m : i = a ∨ i = b) :
        dist (B.Z i) Q ≤ 2*(C.ε*‖h B.f.N (B.X u a b-Q)‖) := by
      linarith only [v.anchor i m,v.small i m,dist_triangle_left (B.Z i) Q ((B.L i).foot (B.X u a b))]
    rw [w,width,len]
    linarith only [pw,close a (.inl rfl),close b (.inr rfl),dist_triangle_right (B.Z a) (B.Z b) Q]
  · rw [w]
    exact v.contact code atStep fixed lo hi (.inl rfl)
  · rw [w]
    exact v.contact code atStep fixed lo hi (.inr rfl)
  · rw [w,width,← dist_eq_norm]
    linarith only [pw,v.small b (.inr rfl),v.small a (.inl rfl),
      dist_triangle_right ((B.L b).foot (B.X u a b)) ((B.L a).foot (B.X u a b)) Q]

end
end Voronoi.Departure
