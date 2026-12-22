import Voronoi.Ribbon.Outer

/-!
# The case of contact diameter comparable to transverse spread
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

def Comparable (c δ : ℝ) (S : Sample R3) := ∃ H, 0 < H ∧
  ∀ i ∈ S.M, c*H ≤ S.d i ∧ δ*S.d i ≤ 32000000*H

theorem comparable (V : Motion) (P : Angles) (a : 0 < c) (l : 0 < δ) :
    Feasible (χ:=none) 0 (fun _ => Comparable c δ) := by
  let K := 32000000/(c*δ)
  have pay : K*(c*δ) = 32000000 := div_mul_cancel₀ _ (mul_pos a l).ne'
  refine (Width.band_count V P).bands K 2 (Slow.const 1) ?_
  rintro q S ⟨H,d,w⟩
  refine ⟨S.d,S.positive_d,?_,fun I sub h => represents h⟩
  intro A
  obtain ⟨i,m⟩ := A.full 0
  obtain ⟨j,n⟩ := A.full 1
  have t := mul_lt_mul_of_pos_left (A.gaps (by decide : (0:Fin 2) < 1) _ m _ n) l
  have e : 0 < K := by unfold K; positivity
  exfalso
  linarith only [t,mul_le_mul_of_nonneg_left (w i (A.sub _ m)).1 (mul_pos l e).le,
    (w j (A.sub _ n)).2,congrArg (·*H) pay]

def Thick (c δ : ℝ) (S : Sample R3) := ∃ N θ w, Wide S N c θ w ∧ θ ≤ 1 ∧
    ∀ i ∈ S.M, δ*S.d i ≤ 16000000*θ*w i

theorem thick (V : Motion) (P : Angles) (a : 0 < c) (l : 0 < δ) :
    Feasible (χ:=none) 0 (fun _ => Thick c δ) := by
  let R := 20100/c
  have g : 20100 ≤ c*R := (mul_div_cancel₀ _ a.ne').ge
  refine by_width (R3 × R3) V (n:=2*V.need+1) (R:=R) (comparable V P a l) (V.slow V.need) ?_
  rintro q S ⟨N,θ,w,p,f,t⟩
  refine ⟨stretch N θ,w,p.gauge,(p.tasks V q g).local_test,?_⟩
  rintro _ _ _ _ I sub ⟨B,h,b⟩ _
  apply represents
  refine ⟨θ*B,mul_pos p.pt h,?_⟩
  intro i m
  obtain ⟨x,y,e,hi⟩ := p.lower _ (sub m)
  have top := (S.s.mark _ (sub m)).spread _ e.left _ e.right
  change dist (S.Q i x) (S.Q i y) ≤ S.d i at top
  have d := (mul_le_mul_of_nonneg_left hi p.pt.le).trans (contract p.pt f p.unit _ _)
  change c*(θ*B) ≤ S.d i ∧ δ*S.d i ≤ _
  constructor
  · linarith only [d,top,mul_le_mul_of_nonneg_left (b i m).1 (mul_pos a p.pt).le,
      mul_pos (mul_pos a p.pt) h]
  linarith only [t _ (sub m),mul_le_mul_of_nonneg_left (b i m).2 p.pt.le]

end
end Voronoi.Ribbon
