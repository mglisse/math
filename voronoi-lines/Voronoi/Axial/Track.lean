import Voronoi.Axial.Middle
import Voronoi.Axial.Corridor
import Voronoi.Exponent.AngularScales
import Voronoi.Exponent.Monomials

/-!
# Continuous selections at four labels
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

open Set
open Angular (slice)

/-- Two sites tie strictly above the other two. The offset of the
intervening site c matters here. The other loser d can be far away. -/
structure Hit (f : Frame E) (a b c d : Site E) (η ε t r x : ℝ) : Prop where
  pos : 0 < r
  width : |η*x| ≤ ε*t
  pa : ‖a.p‖ ≤ ε*r*t
  pb : ‖b.p‖ ≤ ε*r*t
  pc : ‖c.p‖ ≤ ε*r*t
  tie : slice f b r t x = slice f a r t x
  lc : slice f c r t x < slice f a r t x
  ld : slice f d r t x < slice f a r t x

theorem Hit.bound (F : Hit f a b c d η ε t r x) (ph : 0 < η) : η*|x| ≤ ε*t := by
  simpa only [abs_mul,abs_of_pos ph] using F.width

theorem Hit.swap (F : Hit f a b c d η ε t r x) : Hit f b a c d η ε t r x :=
  ⟨F.pos,F.width,F.pb,F.pa,F.pc,F.tie.symm,F.lc.trans_eq F.tie.symm,F.ld.trans_eq F.tie.symm⟩

/-- A positive J bounds the station and its contribution to the
transverse error. J = 0 leaves the two tracks at one common spread. -/
def Limit (J η ε t r x : ℝ) :=
  J = 0 ∨ |r*x| ≤ J ∧ η*J ≤ ε*r*t

theorem Limit.compare {ζ : ℝ} (p : Limit J η ε t r x) (q : Limit J ζ ε s ρ y)
    (shared : J = 0 → η = ζ) (bound : ζ*|y| ≤ ε*s)
    (ph : 0 < η) (pr : 0 < ρ) (ps : 0 < s)
    (hi : ε*r*t ≤ δ*ρ*s) (wide : ε ≤ δ) : η*|y| ≤ δ*s := by
  by_cases z : J = 0
  · rw [shared z]
    exact bound.trans (mul_le_mul_of_nonneg_right wide ps.le)
  have h := (q.resolve_left z).1
  rw [abs_mul,abs_of_pos pr] at h
  apply le_of_mul_le_mul_left _ pr
  linarith only [mul_le_mul_of_nonneg_left h ph.le,(p.resolve_left z).2,hi]

structure Track (f : Frame E) (a b c d : Site E) (η ε θ C : ℝ) (R W : ℝ → ℝ) : Prop where
  pos : 0 < θ
  size : 4*θ ≤ 1
  ph : 0 < η
  cap : η ≤ ε
  tiny : ε ≤ tol
  height : ContinuousOn R (Icc (θ/2) (2*θ))
  coord : ContinuousOn W (Icc (θ/2) (2*θ))
  win : ∀ t ∈ Icc (θ/2) (2*θ), Hit f a b c d η ε t (R t) (W t)
  span : ∀ t ∈ Icc (θ/2) (2*θ), Monomials.Within C (R t) (R θ)

namespace Track
variable {R W S W₂ : ℝ → ℝ} (F : Track f a b c d η ε θ C R W)
include F

theorem center : θ ∈ Icc (θ/2) (2*θ) :=
  ⟨by linarith only [F.pos],by linarith only [F.pos]⟩

theorem main : Hit f a b c d η ε θ (R θ) (W θ) := F.win _ F.center

theorem pose (ht : t ∈ Icc (θ/2) (2*θ)) (near : ‖i.u-f.e‖ ≤ η)
    (tilt : |inner ℝ i.u f.N| ≤ tol*θ) (off : ‖i.p‖ ≤ ε*R t*t) :
    Pose f i θ (R t) t (W t) η := by
  have p := F.win _ ht
  have pt : 0 < t := by linarith only [ht.1,F.pos]
  refine ⟨F.pos,F.size,ht,p.pos,F.ph,F.cap.trans F.tiny,near,tilt,off.trans ?_,
    (p.bound F.ph).trans (mul_le_mul_of_nonneg_right F.tiny pt.le)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right F.tiny p.pos.le) pt.le

theorem blocking {ζ : ℝ} (G : Track f c d i j ζ ε θ C S W₂)
    (lf : Limit J η ε θ (R θ) (W θ))
    (lg : ∀ t ∈ Icc (θ/2) (2*θ), Limit J ζ ε t (S t) (W₂ t))
    (shared : J = 0 → η = ζ)
    (loss : i = a ∧ j = b ∨ i = b ∧ j = a)
    (ca : Arrow f c a θ η) (bc : Arrow f b c θ η)
    (pc : 0 < C) (bound : 4*C ≤ K) : S θ ≤ K*R θ := by
  have w := F.main
  have scale := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right F.tiny w.pos.le) F.pos.le
  have X := F.pose F.center ca.ni ca.ti w.pc
  have z := middle_height X ca bc (w.pa.trans scale) (w.pb.trans scale)
    w.lc (w.lc.trans_eq w.tie.symm) S W₂ G.height G.coord
    (by
      intro t ht large
      have g := G.win t ht
      have pt : 0 < t := by linarith only [F.pos,ht.1]
      have h : ε*R θ*θ ≤ tol*S t*t := by
        have d : R θ*θ ≤ S t*t := by
          linarith only [mul_le_mul_of_nonneg_right large F.pos.le,
            mul_le_mul_of_nonneg_left ht.1 g.pos.le,mul_pos w.pos F.pos]
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul F.tiny d (mul_pos w.pos F.pos).le tol_pos.le
      exact ⟨F.pos,F.size,ht,g.pos,F.ph,F.cap.trans F.tiny,ca.ni,ca.ti,
        g.pa.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right F.tiny g.pos.le) pt.le),
        lf.compare (lg _ ht) shared (g.bound G.ph) F.ph g.pos pt h F.tiny⟩)
    (by
      intro t ht
      have v := G.win t ht
      rcases loss with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨v.lc.le,v.ld.le⟩
      · exact ⟨v.ld.le,v.lc.le⟩)
  obtain ⟨t,ht,low⟩ := z
  linarith only [(G.span t ht).ge,mul_lt_mul_of_pos_left low pc,mul_le_mul_of_nonneg_right bound w.pos.le]

theorem swap : Track f b a c d η ε θ C R W :=
  ⟨F.pos,F.size,F.ph,F.cap,F.tiny,F.height,F.coord,
    fun _ ht => (F.win _ ht).swap,F.span⟩

end Track

end
end Voronoi.Axial
