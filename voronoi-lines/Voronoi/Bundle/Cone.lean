import Voronoi.Bundle.Bridge

/-!
# The count at a common angular scale
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

/-- A terminal group of the stretched order. -/
def Inside (c δ : ℝ) (S : Sample R3 χ) :=
  ∃ θ N w, Scale c δ θ N S w ∧ OneBand S.M w ∧
    ∃ Z : R3, ∀ i ∈ S.M, ∀ x ∈ i,
      dist (stretch N θ (S.Q i x)) (stretch N θ Z) ≤ 2*w i

theorem internal (V : Motion χ) (P : Angles χ) (a : 0 < c) (b : c ≤ 1) :
    Feasible (χ:=χ) 0 (fun _ => Inside c (P.atQ 0).δ) := by
  let U (S : Sample R3 χ) := Positioned S → (∃ θ h, Band c θ h S) ∧
    ∀ ⦃i x y⦄, S.Hit i x y → 6*c*S.d i ≤ dist (S.Q i x) (S.Q i y)
  refine count_at V P (U:=U) ?_ ((band_test V P a b).mono (fun S h => ⟨h.1,h.2 h.1⟩))
  rintro S ⟨θ,N,w,p,⟨B,u,l⟩,Z,z⟩ i hi x hx F m pos
  let O := S.Q i x
  have t := (p.shift O).sub m
  refine ⟨⟨θ,16*θ*B,t.band a u (fun _ h => l _ (m h)) ?_ pos⟩,fun _ _ _ z => t.along z⟩
  intro j hj y hy
  change dist (stretch N θ ((S.inUnits O one_pos).Q j y)) (stretch N θ 0) ≤ _
  rw [origin p.pt]
  unfold O
  linarith only [dist_triangle_right (stretch N θ (S.Q j y)) (stretch N θ (S.Q i x))
      (stretch N θ Z),z j (m hj) y hy,z i hi x hx,(l i hi).2,(l j (m hj)).2]

def Aligned (c δ : ℝ) (S : Sample R3 χ) :=
  ∃ θ N w, Scale c δ θ N S w

theorem aligned (V : Motion χ) (P : Angles χ) (a : 0 < c) (b : c ≤ 1) :
    Feasible (χ:=χ) 0 (fun _ => Aligned c (P.atQ 0).δ) := by
  obtain ⟨K,n,f,s,t⟩ := window_test V P a b
  refine by_width (R3 × R3) V (n:=n) (R:=K) (internal V P a b) s ?_
  rintro q S ⟨θ,N,w,p⟩
  refine ⟨stretch N θ,w,p.gauge,?_,?_⟩
  · intro i _ x _ F m fit A
    let O := S.Q i x
    have d := (p.shift O).sub m
    refine (t q ((S.inUnits O one_pos).within F m) w N θ (d.window ?_) A).mono ?_
    · intro j hj y hy
      change dist (stretch N θ ((S.inUnits O one_pos).Q j y)) (stretch N θ 0) ≤ _
      rw [origin p.pt]
      exact fit _ hj _ hy
    intro x y g v
    obtain ⟨j,m,e⟩ := g v
    exact ⟨j,m,e,d.room a e⟩
  intro i _ x _ F m v g
  exact represents (P:=Inside c (P.atQ 0).δ) (S:=S.within F m) ⟨θ,N,w,p.sub m,v,S.Q i x,g⟩

end
end Voronoi.Bundle
