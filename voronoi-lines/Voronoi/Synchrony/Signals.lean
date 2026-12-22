import Voronoi.Synchrony.Directions
import Voronoi.Breadth.Core

/-!
# How to record a local turn by scalar intervals
-/

namespace Voronoi.Synchrony

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {m l₀' : ℕ}

structure Reading where
  N : R3
  D : ℝ
  r : ℝ

namespace Reading
variable (p : Net m) (c : ℝ) (V : R3)

abbrev Key (m : ℕ) := Option (Fin m)

def t (X : Reading) := inner ℝ V X.N

def gap (X : Reading) := c*X.D/(4*X.r)

def lo (X : Reading) : Key m → ℝ
  | none => -t V X
  | some k => 2*c*inner ℝ (p.dir k) X.N - t V X

def hi (X : Reading) : Key m → ℝ
  | none => -t V X + gap c X
  | some k => 2*c*inner ℝ (p.dir k) X.N - t V X

def Separated (X Y : Reading) :=
  gap c X ≤ t V X-t V Y ∧
  2*c*‖X.N-Y.N‖ ≤ t V X-t V Y

def Good (X Y : Reading) :=
  Dyadic.idx X.r ≤ Dyadic.idx Y.r ∧ Separated c V X Y

variable {X Y : Reading} {c V}

theorem Good.band (a : Good c V X Y) (r : 0 < X.r) (s : 0 < Y.r) : X.r ≤ 2*Y.r :=
  (Dyadic.band r (x:=X.r) rfl).2.trans (mul_le_mul_of_nonneg_left
    ((zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) a.1).trans (Dyadic.lower s)) (by norm_num))

theorem valid (pc : 0 < c) (d : 0 < X.D) (r : 0 < X.r) (k) :
    lo p c V X k ≤ hi p c V X k := by
  rcases k with _|k
  · exact le_add_of_nonneg_right (show 0 ≤ gap c X by unfold gap; positivity)
  exact le_rfl

theorem project (pc : 0 < c) (a : Separated c V X Y) (k) : hi p c V X k ≤ lo p c V Y k := by
  rcases k with _|k
  · change -t V X + gap c X ≤ -t V Y
    linarith only [a.1]
  have z := (real_inner_le_norm (p.dir k) (X.N-Y.N)).trans
    ((mul_le_mul_of_nonneg_right (p.bound _) (norm_nonneg _)).trans_eq (one_mul _))
  rw [inner_sub_right] at z
  simp only [lo,hi]
  linarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ 2*c by positivity),a.2]

theorem swing (pc : 0 < c) (u : ‖V‖ = 1) (r : 0 < X.r)
    (l : ∀ k, hi p c V X k ≤ lo p c V Y k) :
    Swing c X.D X.r X.N Y.N (t V X) (t V Y) := by
  have g : t V X-t V Y ≤ ‖X.N-Y.N‖ := by
    unfold t
    rw [← inner_sub_right]
    exact (real_inner_le_norm V _).trans_eq (by rw [u,one_mul])
  refine ⟨?_,?_,g⟩
  · have h : gap c X ≤ ‖X.N-Y.N‖ := by
      have w := l none
      simp only [lo,hi] at w
      linarith only [g,w]
    exact (div_le_iff₀' (by positivity : 0 < 4*X.r)).mp h
  obtain ⟨k,w⟩ := p.sees (X.N-Y.N)
  rw [inner_sub_right] at w
  have z := l (some k)
  simp only [lo,hi] at z
  linarith only [mul_le_mul_of_nonneg_left w pc.le,z]

end Reading

end
end Voronoi.Synchrony
