import Voronoi.Guard.Exposed
import Voronoi.GuardGrid.Select
import Voronoi.GuardGrid.Padding

/-!
# The protected contacts of a mark in augmented space
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}

def band (S : Sample R3 χ) (i : Finset S.label) := Dyadic.idx (S.r i)
def base (S : Sample R3 χ) (ρ : ℝ) (i : Finset S.label) (q : R3 × ℝ) :=
  ∃ x ∈ i, Protected S ρ i x ∧ q = (S.Q i x,0)

structure Sites (K ρ : ℝ) (S : Sample R3 χ) (z : Finset S.label → R3) : Prop where
  contact : ∀ i ∈ S.M, ∃ x ∈ i, Protected S ρ i x ∧ z i = S.Q i x
  bands : ∀ i ∈ S.M, ∀ j ∈ S.M, S.r i ≤ max 8 (16*K)*S.r j → band S i ≤ band S j

theorem Sites.sub (a : Sites K ρ S z) (m : F ⊆ S.M) : Sites K ρ (S.within F m) z := by
  refine ⟨?_,fun _ h _ l => a.bands _ (m h) _ (m l)⟩
  intro i hi
  obtain ⟨x,hx,t,b⟩ := a.contact _ (m hi)
  exact ⟨x,hx,t.sub m,b⟩

namespace Sites
variable (a : Sites K ρ S z)
include a

theorem spread (h : i ∈ S.M) (l : x ∈ i) : dist (S.Q i x) (z i) ≤ S.d i := by
  obtain ⟨y,m,_,e⟩ := a.contact _ h
  rw [e]
  exact (S.s.mark _ h).spread _ l _ m

theorem compare (m : i ∈ S.M) (n : j ∈ S.M) (q : Protected S ρ j x)
    (close : dist (z i) (S.Q j x) ≤ ρ*S.d j) : band S i ≤ band S j := by
  obtain ⟨y,l,_,r⟩ := a.contact i m
  rw [r] at close
  exact a.bands _ m _ n ((q i m y l close).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (S.positive_r _ n).le))

theorem same (pos : 0 < ρ) (high : ρ ≤ 1) (m : i ∈ S.M) (n : j ∈ S.M)
    (close : dist (place S z i) (place S z j) ≤ ρ/100*max (S.d i) (S.d j)) :
    band S i ≤ band S j := by
  obtain ⟨x,_,q,r⟩ := a.contact _ n
  apply a.compare m n q
  rw [← r]
  apply (limit_pos (S:=S)).trans
  apply close.trans
  have t : max (S.d i) (S.d j) ≤ 2*S.d j := by
    rcases le_total (S.d i) (S.d j) with l|l
    · rw [max_eq_right l]; linarith only [S.positive_d _ n]
    rw [max_eq_left l] at close ⊢
    linarith only [close,mul_le_mul_of_nonneg_right high (S.positive_d _ m).le,
      limit_d (S:=S) (i:=i) (j:=j) (X₀:=z),S.positive_d _ m]
  linarith only [mul_le_mul_of_nonneg_left t pos.le,mul_pos pos (S.positive_d _ n)]

end Sites

end
end Voronoi.Guard
