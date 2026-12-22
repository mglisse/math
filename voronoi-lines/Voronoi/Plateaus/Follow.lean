import Voronoi.Plateaus.Data

/-!
# Paths visiting only marks in lower width ranges
-/

namespace Voronoi.Plateaus

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

variable {h W₀ : Finset S.label → ℝ} {x' y' : S.label}
variable {F₀ : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ}

structure Step (S : Sample R3 χ) (δ : ℝ) (t h : Finset S.label → ℝ)
    (k i j : Finset S.label) : Prop extends Link S 2 δ t k i j where
  lower : h j < h k

theorem reached (g : Reach (Step S δ t h) k n i) :
    i = k ∨ Guard.band S i = Guard.band S k ∧ h i < h k := by
  cases g with
  | start => exact .inl rfl
  | step _ e => exact .inr ⟨e.band,e.lower⟩

namespace Passage
variable (p : Passage S c ε η J δ a t h)
include p

theorem step (mi : i ∈ S.M) (mk : k ∈ S.M) (l : h i < h k)
    (x₀ : (i,x) ∈ C₀) (hx : x ∈ i) (hy : y ∈ i) :
    Span S C₀ (a k) (δ/2*S.d k) (S.Q i x) (S.Q i y) := by
  obtain ⟨d,b⟩ := p.rise _ mi _ mk l
  have u := S.positive_d _ mi
  refine Span.project x₀ ?_ ?_
  · linarith only [Aspect.span mi hx hy,u,p.tiny mi mk d]
  refine (p.toMeasurements.across mi hx hy).trans ?_
  linarith only [b,mul_pos (p.pa _ mi) u]

theorem follow (mk : k ∈ S.M) (g : Reach (Step S δ t h) k n i) (hx : x ∈ i) :
    ∃ z ∈ k, ∃ C, Route S C (k,z) (a k) (n*δ) ∧ (i,x) ∈ C ∧
      (i = k ∨ ∀ u ∈ i, (i,u) ∈ C) := by
  induction g generalizing x with
  | start n =>
    have d := p.pd
    refine ⟨x,hx,{(k,x)},(PathData.start (a:=a) mk hx).more (p.pa _ mk) (by positivity),
      mem_singleton_self _,.inl rfl⟩
  | @step n i j g e ih =>
    obtain ⟨y,hy,hy',l,q⟩ := e.along
    obtain ⟨z,hz,C,path,m,_⟩ := ih hy
    obtain ⟨B,h,all⟩ := p.allowance.move mk e.toLink path y m hy' l q
      (fun _ _ b => p.step e.last mk e.lower b hy')
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ⟨z,hz,B,h,all _ hx,.inr all⟩


theorem answer (mk : k ∈ S.M) (g : Reach (Step S δ t h) k n i)
    (cost : 2*(n*δ) ≤ η) (hx : x ∈ i) :
    ∃ U, ‖U‖ = 1 ∧ ∀ V, ‖U-V‖ ≤ c →
      Answer S c ε J (a k) (t k/2) (S.d k) i x V := by
  obtain ⟨z,hz,C,l,m,r⟩ := p.follow mk g hx
  refine l.answer p.setup p.cap cost (p.pa _ mk) (p.pt _ mk) (p.size _ mk)
    (p.toGroup.obstacle p.choice mk hz) m ?_
  intro u hu
  rcases r with rfl|e
  · exact ⟨_,m,p.near _ mk _ hu _ hx⟩
  refine ⟨(i,u),e _ hu,?_⟩
  change ‖(S.L u).u-(S.L u).u‖ ≤ _
  rw [sub_self,norm_zero]
  exact mul_nonneg (by norm_num) (p.pa _ mk).le

end Passage

end
end Voronoi.Plateaus
