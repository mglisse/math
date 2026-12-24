import Voronoi.Bearings.Contact

/-!
# The graph test for an edge with two assigned points
-/

namespace Voronoi.Bearings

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

open Azimuth
variable {C₁ : Departure.Gauge} {A₁ : Departure.Net C₁}
variable {Z₁ : S.label → R3} {μ ν : ℝ} {a₁ b₁ : Fin n → ℝ}

open Exponent.Height

theorem observe {ε : ℝ} (a : Pick S p N s T B α β x y) (unit : ‖N‖ = 1)
    (tiny : p.ε ≤ ε) (V : Finset S.label)
    (roles : ∀ z ∈ V, S.color z = S.color x ∨ S.color z = S.color y)
    {t₀ : S.label → ℝ} {J₁ : S.label → Finset S.label → Prop}
    (center : ∀ z, z = x ∨ z = y → Centered S B (p.ε/16) N s z (Z₁ z) (t₀ z) (J₁ z))
    (startAt : ∀ i, S.Hit i x y → J₁ x i ∧ J₁ y i)
    (cx : Clear (t₀ x) α β) (cy : Clear (t₀ y) α β) :
    Departure.Across V S.L Z₁ N x y ε α β := by
  obtain ⟨i,k,g,y₀,e,w,d,u,b,start,_,f,l,h⟩ := a
  let δ := dist (normal S i x) N
  have v := angle unit g.mem g.left rfl d u
  have scale : p.ε*(S.r i*δ/4) ≤ ε * ‖Height.h N (S.X i-S.Q i x)‖ :=
    mul_le_mul tiny v.wide (by have := S.positive_r _ g.mem; unfold δ; positivity) (p.pos.le.trans tiny)
  refine ⟨S.X i,S.Q i x,⟨(half_pos (S.positive_r _ g.mem)).trans_le v.low,
    (div_pos d (by norm_num)).trans_le v.lower,v.upper.trans (u.trans tiny),?_,?_,
    g.tie.symm,fun _ m => g.strict (roles _ m)⟩,l.trans v.lower,v.upper.trans h⟩
  · intro z m
    exact ((S.s.mark _ g.mem).spread _ (g.mem_of m) _ g.left).trans (f.trans scale)
  intro z m
  rcases m with rfl|rfl
  · exact ((center _ (.inl rfl)).foot (startAt _ g).1 ⟨_,g,y₀⟩ e rfl d b start g.left f l h cx).trans scale
  exact ((center _ (.inr rfl)).foot (startAt _ g).2 ⟨_,g.symm,y₀.symm⟩ w rfl d b start g.left f l h cy).trans scale

end
end Voronoi.Bearings
