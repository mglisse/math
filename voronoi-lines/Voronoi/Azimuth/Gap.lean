import Voronoi.Azimuth.Local

/-!
# Leaving room for a narrow angular cell and two returns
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

/-- B is the threshold for comparison, D the resolution of the
angular grid. The ratio M can be any prescribed constant. -/
structure Gap (p : Axial.Parameters) (M R : ℝ) : Prop where
  big : 1000000 ≤ R
  cap : 10000 ≤ p.ε*R
  before : 10000*M ≤ R
  axial : 128*p.K ≤ R

theorem gaps (p : Axial.Parameters) (M : ℝ) : ∃ R, Gap p M R := by
  let R := max (max 1000000 (10000/p.ε)) (max (10000*M) (128*p.K))
  refine ⟨R,(le_max_left ..).trans (le_max_left ..),?_,
    (le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩
  rw [mul_comm]
  exact (div_le_iff₀ p.pos).mp ((le_max_right ..).trans (le_max_left ..))

namespace Gap
variable (h : Gap p M R) (u : Annuli (n+2) R)
include h

theorem angles :
    Axial.Intervals p (fun k : Fin n => u.lo k.succ.castSucc/16)
      (fun k => 8*u.hi k.succ.castSucc) := by
  refine ⟨fun _ => div_pos (u.lo_pos _) (by norm_num),
    fun k => by linarith only [u.lo_pos k.succ.castSucc,u.valid k.succ.castSucc],?_⟩
  intro k j lt
  have v := u.gaps (show k.succ.castSucc < j.succ.castSucc by simpa using lt)
  linarith only [v,mul_le_mul_of_nonneg_right h.axial
    ((u.lo_pos k.succ.castSucc).trans_le (u.valid _)).le]

theorem large (first : D ≤ 32*u.hi 0) {k : Fin (n+2)} (later : 0 < k) :
    1000*D ≤ u.lo k ∧ 100*(u.core+D) ≤ u.lo k/2 ∧ 8*D ≤ p.ε*u.lo k := by
  have a := (u.lo_pos 0).trans_le (u.valid _)
  have f := mul_le_mul_of_nonneg_right h.big a.le
  have z := mul_le_mul_of_nonneg_right h.big u.core_pos.le
  have t := mul_le_mul_of_nonneg_left (u.gaps later) p.pos.le
  rw [← mul_assoc] at t
  refine ⟨by linarith only [first,u.gaps later,f,a],
    by linarith only [first,f,z,a,u.core_pos,u.gaps later,u.near k],?_⟩
  linarith only [first,t,mul_le_mul_of_nonneg_right h.cap a.le,a]

theorem trigger (first : D ≤ 32*u.hi 0) (pos : 0 ≤ M) (b : B ≤ M*D)
    {k : Fin (n+2)} (later : 0 < k) : 2*B ≤ u.lo k/2 := by
  have d := mul_le_mul_of_nonneg_left first pos
  have a := (u.lo_pos 0).trans_le (u.valid _)
  linarith only [d,b,u.gaps later,mul_le_mul_of_nonneg_right h.before a.le,u.lo_pos k]

theorem reserve {k : Fin (n+2)} (early : k < Fin.last (n+1)) :
    100*(2*u.hi k) ≤ u.lo (Fin.last (n+1))/2 := by
  have a := (u.lo_pos k).trans_le (u.valid _)
  linarith only [u.gaps early,mul_le_mul_of_nonneg_right h.big a.le,a]

end Gap

end
end Voronoi.Azimuth
