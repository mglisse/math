import Voronoi.Barriers.Margin

/-!
# Excluding another contact between two radii
-/

namespace Voronoi.Barriers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Stations Midpoints
variable {f : Frame R3} {o : Bool} {P₀ : R3} {a₁ b₁ δ₁ : ℝ}

theorem turns.unique {q : Bool} (h : turns S i j x f o) (k : turns S i j x f q) : o = q := by
  cases o <;> cases q <;> first | rfl | (simp [turns,Angular.axes,Frame.flip] at h k; linarith)

namespace Rise

variable (p : Rise S a t i j x z f o)
include p

/-- This test at the common line does not require the other winners
at the middle observation to agree with either outer observation. -/
theorem exclude (mk : k ∈ S.M) (mx : x ∈ k) (sk : Sign S a f k x o)
    (g : 1000*S.r i ≤ S.r k)
    (d : ‖S.Q k x-S.Q i x‖ ≤ s) (c : 16*s ≤ length S j x z)
    (h : 1000*S.r i*s ≤ S.r k*length S i x z)
    (b : S.d k ≤ D) (v : 10*s ≤ D)
    (u : 10^11*D^2 ≤ t i*(a k*S.d k)) : False := by
  have ps := (norm_nonneg _).trans d
  obtain ⟨W,w⟩ := aim p.first.toVisit ps
  have l := w.loss mk mx d p.first.hit g h
  have r := (w.far p ps c).orient p.caps p.first.hit.mem p.first.hit.left
    p.last.hit.mem p.last.hit.left
  have f₀ := l.orient p.caps p.first.hit.mem p.first.hit.left mk mx
  rw [r.unique p.orient] at f₀
  have q := (S.positive_d _ mk).trans_le b
  have pa := pos_of_mul_pos_right ((mul_pos (by norm_num : (0:ℝ) < 10^11)
    (sq_pos_of_pos q)).trans_le u) p.first.pt.le
  have high : 100000000*D^2 ≤ S.r i*angle S i k x*(a k*S.d k) := by
    linarith only [mul_le_mul_of_nonneg_right (w.large p.first.toVisit ps l) pa.le,
      u,sq_nonneg D]
  have low := high.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show S.r i ≤ S.r k by linarith only [g,p.pr]) (show 0 ≤ angle S i k x from norm_nonneg _)) pa.le)
  rw [show angle S i k x = angle S k i x from norm_sub_rev ..] at low high
  have m : 10*‖S.Q i x-S.Q k x‖ ≤ D := by
    rw [norm_sub_rev]
    linarith only [d,v]
  exact f₀.asymm (positive_turn p.caps mk mx p.first.hit.mem p.first.hit.left sk b m le_rfl low high)

end Rise

end
end Voronoi.Barriers
