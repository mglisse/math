import Voronoi.Azimuth.Local

/-!
# Local transverse proximity only at two returning pairs
-/

namespace Voronoi.Azimuth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {p : Axial.Parameters} {C₀ : Axial.Mesh p}
variable {g : Finset S.label → Finset S.label}
variable {N₁ : Finset S.label → R3}
variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

/-- The extra observation on x reuses a partner, which is not specified in advance. -/
def Again (S : Sample R3) (x : S.label) (i j : Finset S.label) :=
  ∃ y, S.Hit i x y ∧ S.Hit j x y

theorem Again.sub (u : I ⊆ S.M) (h : Again (S.within I u) x i j) :
    Again S x i j := by
  obtain ⟨y,a,b⟩ := h
  exact ⟨y,⟨u a.mem,a.left,a.right,a.ne⟩,⟨u b.mem,b.left,b.right,b.ne⟩⟩

/-- At x require that its pair is also seen close to the reference
normal on z. At z require a return much farther from that normal. -/
def Check (S : Sample R3) (B ε : ℝ) :=
  ∀ i j k l x z, Again S x i k → Again S z j l →
    let δ := dist (normal S i x) (normal S j z)
    B ≤ δ → 8*dist (normal S k x) (normal S j z) ≤ δ →
    8*δ ≤ dist (normal S l z) (normal S j z) →
    ‖(S.L z).residual (S.Q i x)‖ ≤ ε*(S.r i*δ)

theorem Check.sub (h : Check S B ε) (u : I ⊆ S.M) : Check (S.within I u) B ε :=
  fun _ _ _ _ _ _ a b => h _ _ _ _ _ _ (a.sub u) (b.sub u)

theorem Check.near (h : Check S B (p.ε/16)) (a : Again S x i k) (b : Again S z j l)
    (turn : δ = dist (normal S i x) N) (large : 2*B ≤ δ)
    (start : 100*dist (normal S k x) N ≤ δ)
    (core : 100*dist (normal S j z) N ≤ δ)
    (later : 100*δ ≤ dist (normal S l z) N) :
    ‖(S.L z).residual (S.Q i x)‖ ≤ p.ε*(S.r i*δ/4) := by
  have ab := dist_triangle_right (normal S i x) (normal S j z) N
  have ba := dist_triangle (normal S i x) (normal S j z) N
  have pos := dist_nonneg (x:=normal S i x) (y:=N)
  have t := h i j k l x z a b (by linarith only [large,turn,ba,core,pos])
    (by linarith only [turn,ba,start,core,pos,
      dist_triangle_right (normal S k x) (normal S j z) N])
    (by linarith only [turn,ab,core,later,pos,
      dist_triangle (normal S l z) (normal S j z) N])
  obtain ⟨_,u,_⟩ := a
  refine t.trans ?_
  have hi : dist (normal S i x) (normal S j z) ≤ 4*δ :=
    by linarith only [ab,turn,core,pos]
  linarith only [mul_le_mul_of_nonneg_left hi (mul_pos p.pos (S.positive_r _ u.mem)).le]

end
end Voronoi.Azimuth
