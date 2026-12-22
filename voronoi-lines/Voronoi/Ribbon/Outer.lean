import Voronoi.Ribbon.Wide
import Voronoi.Ribbon.Spatial

/-!
# The stretched order followed by the order of radius groups
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

structure Full (P : Angles) (S : Sample R3) (N : R3) (c ε b θ : ℝ)
    (w : Finset S.label → ℝ) : Prop extends Wide S N c θ w where
  slope : 2*θ ≤ c
  length : ∀ i ∈ S.M, 4000*S.d i < S.r i
  side : ∀ i ∈ S.M, 100*b*S.d i ≤ w i
  fit : ∀ i ∈ S.M, 16000000*θ*w i ≤ (P.atQ 0).δ*S.d i

theorem Full.sub (p : Full P S N c ε b θ w) (a : I ⊆ S.M) :
    Full P (S.within I a) N c ε b θ w := by
  exact ⟨p.toWide.sub a,p.slope,fun _ m => p.length _ (a m),fun _ m => p.side _ (a m),
    fun _ m => p.fit _ (a m)⟩

theorem Full.inside (p : Full P S N c ε b θ w) (a : Setup P c ε b)
    (u : OneBand S.M w) (l : ∀ i ∈ S.M, ∀ x ∈ i,
      dist (stretch N θ (S.Q i x)) (stretch N θ Z) ≤ 2*w i) :
    Inside P c ε b S := by
  obtain ⟨B,pb,band⟩ := u
  have t := p.pt
  refine ⟨N,Z,θ,16*θ*B,a,p.unit,p.pt,by positivity,p.slope,p.length,p.dir,?_,?_,?_,?_,?_⟩
  · intro i m
    linarith only [mul_le_mul_of_nonneg_left (p.narrow _ m) t.le,
      mul_le_mul_of_nonneg_left (band _ m).2 (mul_pos p.pc t).le,mul_pos (mul_pos p.pc t) pb]
  · intro i m
    linarith only [mul_le_mul_of_nonneg_left (p.side _ m) t.le,
      mul_le_mul_of_nonneg_left (band _ m).2 t.le,mul_pos t pb]
  · intro i m
    linarith only [p.fit _ m,mul_le_mul_of_nonneg_left (band _ m).1 t.le]
  · intro i m x h
    linarith only [mul_le_mul_of_nonneg_left ((l i m x h).trans
      (mul_le_mul_of_nonneg_left (band _ m).2 (by norm_num))) t.le]
  intro i m
  obtain ⟨x,y,e,t₀⟩ := p.lower _ m
  refine ⟨x,y,e,?_⟩
  linarith only [mul_le_mul_of_nonneg_left t₀ t.le,
    mul_le_mul_of_nonneg_left (band _ e.mem).1 (mul_pos p.pc t).le,mul_pos (mul_pos p.pc t) pb]

def Prepared (P : Angles) (c ε b : ℝ) (S : Sample R3) :=
  ∃ N θ w, Full P S N c ε b θ w

theorem prepared (V : Motion) (t : Setup P c ε b) : Guard.Bound (χ:=none) (Prepared P c ε b) := by
  obtain ⟨m,cut⟩ := partition t
  obtain ⟨l,f,s,next⟩ := ready t V
  let R := 20100/c
  have u : 20100 ≤ c*R := (mul_div_cancel₀ _ t.pc.ne').ge
  refine spatial_radius (R3 × R3) V (a:=2*V.need+1) (b:=l) (m:=m) (R:=R)
    (V.slow V.need) s ?_
  rintro S ⟨N,θ,w,p⟩
  refine ⟨stretch N θ,w,p.tasks V _ u,?_⟩
  intro I sub Z band reach
  obtain ⟨d,a,g⟩ := cut _ ((p.sub sub).inside (Z:=Z) t band reach)
  exact ⟨d,a,fun F h ne k => next _ (g F h ne k)⟩

end
end Voronoi.Ribbon
