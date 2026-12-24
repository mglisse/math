import Voronoi.Breadth.Core
import Voronoi.Breadth.Annuli
import Voronoi.Ribbon.Blocks

/-!
# Scalar annuli give angular annuli for all edges at once
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {tag : Keys S n} {val : Value S} {z z' : S.label}

structure WideGap (c κ K : ℝ) : Prop where
  two : 2 ≤ K
  core : 400 ≤ c*c*c*K
  gap : 160*κ ≤ c*K

theorem wide_gap (pc : 0 < c) (κ : ℝ) : ∃ K, WideGap c κ K := by
  let K := max 2 (max (400/(c*c*c)) (160*κ/c))
  refine ⟨K,le_max_left _ _,?_,?_⟩
  · rw [mul_comm _ K,← div_le_iff₀ (by positivity : 0 < c*c*c)]
    exact le_max_of_le_right (le_max_left _ _)
  rw [mul_comm c K,← div_le_iff₀ pc]
  exact le_max_of_le_right (le_max_right _ _)

theorem Swing.strict (d₀ : Swing c D r N O a b) (p : 0 < c) (pr : 0 < r)
    (pd : 0 < D) : b < a := by
  have t := pos_of_mul_pos_right ((mul_pos p pd).trans_le d₀.move)
    (mul_pos (by norm_num) pr).le
  linarith only [mul_pos p t,d₀.lo]

theorem Swing.control (d₀ : Swing c D r N O a b) (p : 0 < c) :
    c*‖N-O‖ ≤ dist a b ∧ dist a b ≤ ‖N-O‖ := by
  rw [Real.dist_eq,abs_of_nonneg ((mul_nonneg p.le (norm_nonneg _)).trans d₀.lo)]
  exact ⟨d₀.lo,d₀.hi⟩

variable {o t : ℝ}

theorem WideGap.control (g : WideGap c κ K) (pc : 0 < c)
    (h₁ : dist a o ≤ ρ) (h₂ : dist b o ≤ ρ)
    (r₀ : 0 < ρ) (h₃ : K*ρ ≤ L) (span : dist t o ∈ Set.Icc L H)
    (d₀ : c*‖X-N‖ ≤ dist t b ∧ dist t b ≤ ‖X-N‖) :
    0 < ‖X-N‖ ∧ 100*(a-b) ≤ c*c*c*‖X-N‖ ∧
    L ≤ 2*‖X-N‖ ∧ c*‖X-N‖ ≤ 2*H := by
  have d₁ : 2*ρ ≤ L := (mul_le_mul_of_nonneg_right g.two r₀.le).trans h₃
  have v : L ≤ 2*‖X-N‖ := by
    linarith only [d₀.2,d₁,h₂,span.1,dist_triangle t b o]
  have pc₃ : 0 < c*c*c := by positivity
  have z : a-b ≤ 2*ρ := by
    have e := dist_triangle_right a b o
    rw [Real.dist_eq a b] at e
    linarith only [le_abs_self (a-b),e,h₁,h₂]
  refine ⟨by linarith only [d₁,r₀,v],?_,v,?_⟩
  · linarith only [z,mul_le_mul_of_nonneg_right g.core r₀.le,
      mul_le_mul_of_nonneg_left h₃ pc₃.le,mul_le_mul_of_nonneg_left v pc₃.le]
  linarith only [d₀.1,d₁,r₀,h₂,span.1,span.2,dist_triangle_right t b o]

open Polar

theorem Pin.seen (p : Setup c ε η J) (dir : Aligned S c) (high : 100*c ≤ δ)
    (unit : ‖N‖ = 1) (e : Pin S ε s D i x y z) (d : 0 < D)
    (e₀ : Pin S ε s E j x y z') (size : S.d j ≤ E)
    (a₀ : Swing c E (S.r j) (normal S j z') N a b)
    (cap : ‖normal S i z-N‖ ≤ c)
    (g : WideGap c κ K) (h₁ : dist a o ≤ ρ) (h₂ : dist b o ≤ ρ)
    (r₀ : 0 < ρ) (h₃ : K*ρ ≤ L) (span : dist t o ∈ Set.Icc L H)
    (order : Swing c D (S.r i) (normal S i z) N t b ∨
      (Swing c A R N (normal S i z) b t ∧
        Clearance c s (S.r j) (S.r i) (normal S j z') (normal S i z))) :
    Witness S N δ i x y ∧ L ≤ 20*β S N i ∧ c*β S N i ≤ 8*H := by
  have link : c*‖normal S i z-N‖ ≤ dist t b ∧ dist t b ≤ ‖normal S i z-N‖ := by
    rcases order with v|v
    · exact v.control p.pos
    rw [norm_sub_rev,dist_comm]
    exact v.1.control p.pos
  obtain ⟨pos,near,lo,hi⟩ := g.control p.pos h₁ h₂ r₀ h₃ span link
  have alt := order.imp Swing.move And.right
  obtain ⟨hit,l,u⟩ := e.usable p dir high unit d e₀ size a₀ near cap pos alt
  exact ⟨hit,by linarith only [l,lo],by linarith only [hi,mul_le_mul_of_nonneg_left u p.pos.le]⟩

end
end Voronoi.Breadth
