import Voronoi.Bundle.Ranges
import Voronoi.Guard.All

/-!
# Combining all angular scales, including the transverse case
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

variable {κ : ℝ}

theorem count_cone (V : Motion χ) (P : Angles χ) (pc : 0 < c) (sc : c ≤ 1) (t : 10000*c ≤ τ)
    (u : 16*κ ≤ c) (v : 402*(8*κ) ≤ (P.atQ 0).δ*c) :
    Guard.Bound (χ:=χ) (InCone τ κ) := by
  have oriented : Guard.Bound (χ:=χ) (fun S => ∃ N, Aligned c (P.atQ 0).δ (orient S N)) := by
    obtain ⟨f,s,h⟩ := Guard.Bound.of_feasible (aligned V P pc sc)
    exact ⟨f,s,fun S ⟨N,l⟩ => h (orient S N) l⟩
  refine (Guard.Bound.of_feasible (Guard.wide_count V P 201)).split oriented ?_
  rintro S ⟨a,p,l,N,n,h⟩
  let f := fun i => decide (S.r i ≤ 201*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (m : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp m).2
  by_cases z : f i = true
  · exact .inl (fun _ m => of_decide_eq_true ((eq _ m).trans z))
  refine .inr (scale_of_cone pc sc t u v ⟨a,p,l,N,n,fun _ m => h _ (sub m)⟩ ?_)
  exact fun _ m => lt_of_not_ge (fun e => z ((eq _ m).symm.trans (decide_eq_true e)))

def Good (τ : ℝ) (S : Sample R3 χ) :=
  ∀ i ∈ S.M, ∃ s d W, Relative S.L τ i (S.X i) s d W

def tag (τ : ℝ) : ScaleTag τ where
  test L i X s _ := ∃ d W, Relative L τ i X s d W
  pos := by rintro α L i X s d ⟨_,_,p⟩; exact p.pos
  angle := by rintro α L i X s d ⟨_,_,p⟩; exact p.angle

theorem all_ranges (V : Motion χ) (P : Angles χ) (p : 0 < τ) : Guard.Bound (χ:=χ) (Good τ) := by
  let c := min τ 1 / 10000
  let κ := (P.atQ 0).δ*c/5000
  have a : 0 < c := by unfold c; positivity
  have b : c ≤ 1 := by unfold c; linarith only [min_le_right τ (1:ℝ)]
  have t : 10000*c ≤ τ := by unfold c; linarith only [min_le_left τ (1:ℝ)]
  have d := (P.atQ 0).pos
  have l : 0 < κ := by unfold κ; positivity
  have u : 16*κ ≤ c := by
    unfold κ
    linarith only [mul_le_mul_of_nonneg_right (P.atQ 0).small a.le,a]
  have v : 402*(8*κ) ≤ (P.atQ 0).δ*c := by
    unfold κ
    linarith only [mul_pos d a]
  have base : Guard.Bound (χ:=χ) ((tag τ).InPatch κ) := by
    obtain ⟨f,s,h⟩ := count_cone V P a b t u v
    refine ⟨f,s,?_⟩
    rintro S ⟨a,p,l,N,n,r⟩
    refine h S ⟨a,p,l,N,n,?_⟩
    intro i m
    obtain ⟨z,s,q,d,W,g⟩ := r i m
    exact ⟨z,s,d,W,q,g⟩
  exact ScaleTag.count V P p l base

end
end Voronoi.Bundle
