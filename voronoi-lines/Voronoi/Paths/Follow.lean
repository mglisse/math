import Voronoi.Paths.Moves

/-!
# Following the path back to a suitable contact of its first sphere
-/

namespace Voronoi.Paths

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

namespace PathData
variable (p : PathData S K δ a t)
theorem start (m : k ∈ S.M) (h : x ∈ k) :
    Route S {(k,x)} (k,x) (a k) 0 := by
  refine ⟨mem_singleton_self _,?_,?_,?_,?_⟩ <;> intro q l <;> rw [mem_singleton.mp l]
  · exact ⟨m,h⟩
  · rw [sub_self,norm_zero,mul_zero,zero_mul]
  rw [zero_mul]
  exact Span.zero

include p
theorem follow (mk : k ∈ S.M) (g : Reach (Link S K δ t) k n i) (hx : x ∈ i) :
    ∃ z ∈ k, ∃ C, Route S C (k,z) (a k) (n*δ) ∧ (i,x) ∈ C ∧
      (i = k ∨ ∀ u ∈ i, (i,u) ∈ C) := by
  induction g generalizing x with
  | start n =>
    have d := p.pd
    refine ⟨x,hx,{(k,x)},(start (a:=a) mk hx).more (p.pa _ mk) (by positivity),
      mem_singleton_self _,.inl rfl⟩
  | @step n i j g e ih =>
    obtain ⟨y,hy,hy',l,q⟩ := e.along
    obtain ⟨z,hz,C,path,m,_⟩ := ih hy
    obtain ⟨B,h,all⟩ := p.toAllowance.move mk e path y m hy' l q
      (fun _ _ b => p.step e.last mk e.band e.small b hy')
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ⟨z,hz,B,h,all _ hx,.inr all⟩

end PathData

namespace Room
variable (p : Room S K c ε η J δ a t)
include p

theorem follow (mk : k ∈ S.M) (g : Reach (Link S K δ t) k n i) (hx : x ∈ i) :
    ∃ z ∈ k, ∃ C, Route S C (k,z) (a k) (n*δ) ∧ (i,x) ∈ C ∧
      ∀ u ∈ i, ∃ q ∈ C, ‖(S.L u).u-dir S q‖ ≤ 8*a k := by
  obtain ⟨z,hz,C,h,m,r⟩ := p.steps.follow mk g hx
  refine ⟨z,hz,C,h,m,?_⟩
  intro u hu
  rcases r with rfl|e
  · exact ⟨_,m,p.near _ mk _ hu _ hx⟩
  refine ⟨(i,u),e _ hu,?_⟩
  change ‖(S.L u).u-(S.L u).u‖ ≤ _
  rw [sub_self,norm_zero]
  exact mul_nonneg (by norm_num) (p.pa _ mk).le

theorem responds (mk : k ∈ S.M) (g : Reach (Link S K δ t) k n i)
    (cost : 2*(n*δ) ≤ η) (hx : x ∈ i) :
    ∃ U, ‖U‖ = 1 ∧ ∀ V, ‖U-V‖ ≤ c →
      Answer S c ε J (a k) (t k/2) (S.d k) i x V := by
  obtain ⟨z,hz,C,h,m,r⟩ := p.follow mk g hx
  exact h.answer p.setup p.cap cost (p.pa _ mk) (p.pt _ mk) (p.size _ mk)
    (p.toGroup.obstacle p.choice mk hz) m r

end Room

theorem reached (g : Reach (Link S K δ t) k n i) :
    i = k ∨ Guard.band S i = Guard.band S k ∧ K*S.d i ≤ S.d k := by
  cases g with
  | start => exact .inl rfl
  | step _ e => exact .inr ⟨e.band,e.small⟩

end
end Voronoi.Paths
