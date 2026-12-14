import Voronoi.Anchors.Normal

/-!
# Angle steps on a single height band
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B α θ κ : ℝ} {M' O : R3} {a : Finset S.label → ℝ}

open NearFoot

structure Narrow (c ε H : ℝ) (N : R3) (S : Sample R3 χ) : Prop where
  sm : SmallDiameter H S
  axis : Axis S N 201
  close : CloseAxis S N c
  tiny : Tiny ε S

theorem Narrow.sub (d : Narrow c ε H N S) {U} (h : U ⊆ S.M) :
    Narrow c ε H N (S.within U h) :=
  ⟨d.sm.sub h,d.axis.sub h,d.close.sub h,d.tiny.sub h⟩

theorem beta_scale (S : Sample R3 χ) (N : R3) (p : 0 < R) : β (S.scaled p) N = β S N := by
  ext i
  rw [Sample.beta,Sample.scaled_W,Sample.scaled_Z,div_div_div_cancel_right₀ p.ne',Sample.beta]

theorem Positive.scale (p : Positive N S) (r : 0 < R) : Positive N (S.scaled r) := by
  intro i hi
  rw [beta_scale]
  exact p i hi

theorem after_scaling (r : 0 < R) (q l : ℕ)
    (test : ∀ A : Series (S.scaled r) (β (S.scaled r) N) b K, Sparse univ A.record q l)
    (A : Series S (β S N) b K) : Sparse univ A.record q l := by
  rw [beta_scale] at test
  refine (test ⟨A.part,A.sub,A.full,A.gaps⟩).mono ?_
  intro x y g t
  obtain ⟨i,hi,z⟩ := g t
  exact ⟨i,hi,z.mem,z.left,z.right,z.ne⟩

theorem flat (test : Horizontal χ α θ)
    (pa : 0 < α) (cut : α ≤ 1/100) (cap : θ ≤ 1)
    (pc : 0 < c) (low : c ≤ 1/10000) (cost : 64*c ≤ α) (tiny : ε ≤ c)
    (ht : 2*201 ≤ H) (ch : 4 ≤ θ*H) :
    Pass (χ:=χ) (fun N S => Narrow c ε H N S ∧ OneBand S.M (S.Z N)) := by
  obtain ⟨κ,b,f,_,slow,t⟩ := test
  refine ⟨max 16 (6*κ),b+1+1,f,slow,?_⟩
  rintro q S N ⟨w,r,p,band⟩ pos
  have a := initial_at le_rfl ht ch w.sm (w.tiny.some tiny) w.axis w.close p band
  apply after_scaling p
  intro A
  have small := (w.tiny.scale p).grow (show ε ≤ 1/100 by linarith only [low,tiny])
  obtain ⟨O,M',j,v,g⟩ := prepare_view a small pc low cap pa cut cost ((A.full 0).mono (A.sub 0))
  exact prepared v O (pos.scale p) (t q _ M' j g) A

end
end Voronoi.Anchors
