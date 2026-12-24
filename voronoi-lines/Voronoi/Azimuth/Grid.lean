import Voronoi.Azimuth.Panel
import Voronoi.Azimuth.Gap

/-!
# Reading the two returns from an order of the normals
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

structure Grid (p : Axial.Parameters) (S : Sample R3) (D : ℝ)
    (w : Finset S.label → R3) : Prop where
  pos : 0 < D
  short : ∀ i ∈ S.M, S.d i ≤ S.r i*D
  unit : ∀ j ∈ S.M, ‖w j‖ = 1
  cap : ∀ i ∈ S.M, ∀ x ∈ i, ∀ j ∈ S.M, 4*dist (normal S i x) (w j) ≤ p.ε
  near : ∀ i ∈ S.M, ∀ x ∈ i, dist (normal S i x) (w i) ≤ D
  separate : ∀ i ∈ S.M, ∀ j ∈ S.M, 0 < dist (w i) (w j) → D ≤ 32*dist (w i) (w j)

namespace Grid
variable (v : Grid p S D N₁) (h : Gap p M R) (u : Annuli (n+2) R)
include v

theorem first (mj : j ∈ S.M) (e : u.record (occurrences S.M) N₁ j x y) :
    D ≤ 32*u.hi 0 := by
  obtain ⟨i,m,l,r⟩ := e.2 0
  exact (v.separate _ (Sample.hit (S:=S) m).mem _ mj ((u.lo_pos _).trans_le l)).trans
    (mul_le_mul_of_nonneg_left r (by norm_num))

theorem center (mi : i ∈ S.M) (mx : x ∈ i) (l : dist (N₁ i) (N₁ j) ≤ u.core) :
    dist (normal S i x) (N₁ j) ≤ u.core+D := by
  linarith only [dist_triangle (normal S i x) (N₁ i) (N₁ j),v.near _ mi _ mx,l]

include h

theorem turn (mi : i ∈ S.M) (mx : x ∈ i) (low : D ≤ 32*u.hi 0) {k : Fin (n+2)}
    (later : 0 < k) (t : dist (N₁ i) (N₁ j) ∈ Set.Icc (u.lo k) (u.hi k)) :
    u.lo k/2 ≤ dist (normal S i x) (N₁ j) ∧ dist (normal S i x) (N₁ j) ≤ 2*u.hi k := by
  have a := (h.large u low later).1
  have b := v.near _ mi _ mx
  have c := dist_triangle (N₁ i) (normal S i x) (N₁ j)
  rw [dist_comm (N₁ i) (normal S i x)] at c
  constructor
  · linarith only [a,b,c,t.1,v.pos]
  linarith only [a,b,dist_triangle (normal S i x) (N₁ i) (N₁ j),t.2,u.valid k,v.pos]

theorem live (mj : j ∈ S.M) (e : u.record (occurrences S.M) N₁ j x y) :
    Active S (N₁ j) (u.core+D) (u.lo (Fin.last (n+1))/2) x ∧
    Active S (N₁ j) (u.core+D) (u.lo (Fin.last (n+1))/2) y := by
  obtain ⟨i,g,z⟩ := e.1
  obtain ⟨l,a,t⟩ := e.2 (Fin.last (n+1))
  have b : S.Hit i x y := Sample.hit g
  have c : S.Hit l x y := Sample.hit a
  have lt : 0 < Fin.last (n+1) := Fin.last_pos
  exact ⟨⟨i,l,⟨y,b,c⟩,v.center u b.mem b.left z,
      (v.turn h u c.mem c.left (v.first u mj e) lt t).1⟩,
    ⟨i,l,⟨x,b.symm,c.symm⟩,v.center u b.mem b.right z,
      (v.turn h u c.mem c.right (v.first u mj e) lt t).1⟩⟩

end Grid

end
end Voronoi.Azimuth
