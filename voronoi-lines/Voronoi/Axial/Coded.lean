import Voronoi.Axial.Parameters

/-!
# Recovering the direction cap from two observations
-/

namespace Voronoi.Axial

open Exponent Exponent.Nearest Exponent.Height
open scoped Classical
noncomputable section

open Set
variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L : ι → Site R3}
variable {N O P Q u v w X Y : R3}
variable {x y s t r R D H J K M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n m : ℕ} {l₀ z₀ : Fin n → ℝ}
variable {l₁ z₁ : Fin m → ℝ} {S : ι → Site R3} {G : ι → ι → Prop}
variable {p : Parameters}

def InStep (V : Finset ι) (L : ι → Site R3) (N : R3) (a b : ι) (ε x y : ℝ) :=
  ∃ X Q, Spot V L N a b ε X Q ∧ Polar.slope N (X-Q) ∈ Icc x y

def Coded (V : Finset ι) (L : ι → Site R3) (f : Frame R3) (a b : ι) (ε x y : ℝ) :=
  ∃ X Q, Spot V L f.N a b ε X Q ∧ Polar.slope f.N (X-Q) ∈ Icc x y ∧
    ‖Polar.ray f.N (X-Q)-f.T‖ < ε

namespace Coded

theorem flip (D : Coded V L f a b ε x y) : Coded V L f b a ε x y := by
  obtain ⟨X,Q,u,h,m⟩ := D
  exact ⟨X,Q,u.flip,h,m⟩

theorem face (D : Coded V L f a b ε x y) (same : ∀ i, (L i).Same (S i)) :
    Coded V S f a b ε x y := by
  obtain ⟨X,Q,u,h,m⟩ := D
  exact ⟨X,Q,u.face same,h,m⟩

variable (obs : Coded V L f a b p.ε x y)
include obs

theorem size : x ≤ 1 := by
  obtain ⟨_,_,u,h,_⟩ := obs
  linarith only [h.1,u.cap,p.tiny]

theorem tilt : |inner ℝ (L a).u f.N| ≤ 2*y := by
  obtain ⟨_,_,u,h,_⟩ := obs
  linarith only [h.2,u.tilt f.normN (by linarith only [p.tiny]) (i:=a) (.inl rfl)]

theorem axis (front : 0 ≤ inner ℝ (L a).u f.e)
    (earlier : |inner ℝ (L a).u f.N| ≤ p.ε*(4*(x/16))) :
    ‖(L a).u-f.e‖ ≤ p.δ := by
  obtain ⟨_,_,u,h,m⟩ := obs
  exact (u.axis p.pos p.tiny m (.inl rfl) front (by
    linarith only [earlier,mul_le_mul_of_nonneg_left h.1 p.pos.le,mul_pos p.pos u.pos])).trans p.small

theorem test (ma : a ∈ V) (mb : b ∈ V) (mc : c ∈ V) (md : d ∈ V)
    (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d) :
    meeting L f p.δ (x/16) (p.D*y) a b c d := by
  obtain ⟨X,Q,u,h₀,m⟩ := obs
  let r := z f.N (X-Q)
  let t := Polar.slope f.N (X-Q)
  have size : r*t = ‖h f.N (X-Q)‖ := mul_div_cancel₀ _ u.height.ne'
  have pY := u.pos.trans_le h₀.2
  have n : p.ε*‖h f.N (X-Q)‖ ≤ p.δ*r*t := by
    rw [mul_assoc,size]
    exact mul_le_mul_of_nonneg_right p.le (norm_nonneg _)
  have start : 16*(x/16) ≤ t := by unfold t; linarith only [h₀.1]
  have stop : 8*t ≤ p.D*y := by
    unfold t
    linarith only [h₀.2,pY,mul_le_mul_of_nonneg_right p.length pY.le]
  refine ⟨⟨X,Q,r,t⟩,u.ray p.tiny m,start,stop,u.tie,u.strict c mc ac.symm bc.symm,
    u.strict d md ad.symm bd.symm,?_⟩
  intro i hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  have mk : k ∈ V := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> assumption
  exact (u.near _ mk).trans n

end Coded

end
end Voronoi.Axial
