import Voronoi.Rising.Steps

/-!
# Constants for the two graph tests
-/

namespace Voronoi.Rising

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3} {B₀ : Stations.Data S.label}
variable {F₀ : Finset (Finset S.label)}

def base (P : Angles χ) := 1000000*Width.cut (P.atQ 0)

structure Units (P : Angles χ) (c ε η J K : ℝ) : Prop extends Setup c ε η J where
  pk : 1 ≤ K
  low : 100*c ≤ (P.atQ 0).δ
  banded : K ≤ J
  large : 1000000000000 ≤ J
  narrow : 100000000*c ≤ 1
  room : base P*K*c ≤ 1

theorem positive (P : Angles χ) : 0 < base P :=
  mul_pos (by norm_num) (by linarith only [Width.pos_cut (P.atQ 0)])

theorem units (P : Angles χ) (l : 1 ≤ K) : ∃ c ε η J, Units P c ε η J K := by
  let c := min (1/100000000) (min ((P.atQ 0).δ/100) (1/(base P*K)))
  have hp := (P.atQ 0).pos
  have bp := positive P
  have kp := zero_lt_one.trans_le l
  have pc : 0 < c := by unfold c; positivity
  have hi : c ≤ 1/100000000 := min_le_left ..
  have lo : c ≤ (P.atQ 0).δ/100 := le_trans (min_le_right ..) (min_le_left ..)
  have f : base P*K*c ≤ 1 := (le_div_iff₀' (mul_pos bp kp)).mp
    (le_trans (min_le_right ..) (min_le_right ..))
  obtain ⟨ε,η,J,d⟩ := Setup.make pc (by linarith only [hi])
  let m := max J (max K 1000000000000)
  have h : Setup c ε η m := {d with
    band := d.band.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))}
  exact ⟨c,ε,η,m,h,l,by linarith only [lo],le_max_of_le_right (le_max_left ..),
    le_max_of_le_right (le_max_right ..),by linarith only [hi],f⟩

namespace Units
variable (p : Units P c ε η J K) (h : Group S c J a t)
include p h

theorem thin (mi : i ∈ S.M) : 1000000000*S.d i ≤ t i := by
  rw [h.size _ mi]
  linarith only [mul_le_mul_of_nonneg_left (h.small _ mi) (h.pt _ mi).le,
    mul_le_mul_of_nonneg_left p.narrow (h.pt _ mi).le,h.pt _ mi]

theorem budget (mi : i ∈ S.M) (e : w i ≤ 4*K*S.d i) :
    base P*(2*w i) ≤ t i := by
  rw [h.size _ mi] at e
  have kp := zero_lt_one.trans_le p.pk
  linarith only [mul_le_mul_of_nonneg_left e (positive P).le,
    mul_le_mul_of_nonneg_left (h.small _ mi) (mul_pos (mul_pos (positive P) kp) (h.pt _ mi)).le,
    mul_le_mul_of_nonneg_right p.room (h.pt _ mi).le,h.pt _ mi]

end Units

end
end Voronoi.Rising
