import Voronoi.Beacons.Pressure

/-!
# Excluding an intermediate radius with one comparison at the common cell
-/

namespace Voronoi.Beacons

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
variable {o' : Bool}
open Rails Barriers

variable {w : S.label}
variable (p : Entry S a t i x y z A f o o') (q : Entry S a t j x v z A f o o')
    (w₀ : Entry S a t k x u w B f o o')
include p q w₀

theorem block (d : Near S t i j x y v) (jump : 1000*S.r i ≤ S.r j)
    (b : B ≤ A) (ret : Return S t i j k x y v u)
    (small : 10^16 * B^2 * length S j x v ≤ t i)
    (first : 1000*S.r i ≤ S.r k) (last : S.r k ≤ 2*S.r j) : False := by
  have common : ∃ O ρ, 0 < ρ ∧ InRange S i x y A O ρ ∧ InRange S j x v A O ρ ∧
      InRange S k x u A O ρ := by
    rcases ret with ⟨_,l⟩|⟨_,l⟩
    · exact ⟨_,_,p.pl,at_self p.hit p.one,at_neighbor d p.toThin q.toThin le_rfl le_rfl,
        at_neighbor l p.toThin w₀.toThin le_rfl b⟩
    exact ⟨_,_,q.pl,at_neighbor d.symm q.toThin p.toThin le_rfl le_rfl,
      at_self q.hit q.one,at_neighbor l q.toThin w₀.toThin le_rfl b⟩
  obtain ⟨O,ρ,l,h,e,g⟩ := common
  have n : Barriers.Bin S a t i j x y v z (A^5*ρ) (A^10) f o o' :=
    ⟨p.mark h l,q.mark e l,h.move p.big l e,jump⟩
  exact n.exclude (g.view w₀.toThin b l) w₀.sign w₀.way (h.move p.big l g) (e.move p.big l g)
    (ret.imp And.left And.left) small (time w₀.toThin le_rfl) (sq_nonneg B)
    w₀.eq first last

/-- The gap between indices pays for the smaller mark's pressure
relative to its own short length. -/
theorem exclude (d : Near S t i j x y v) (jump : 1000*S.r i ≤ S.r j)
    (b : B ≤ A) (ret : Return S t i j k x y v u)
    (band : C^2*a i ≤ 1) (gap : B^4 ≤ C)
    (hi : Tilted.Located S t O ρ i) (hj : Tilted.Located S t O ρ j)
    (same : low C (S.d j) ρ = low C (S.d i) ρ)
    (first : 1000*S.r i ≤ S.r k) (last : S.r k ≤ 2*S.r j) : False := by
  have t₀ : 10^41*B^2 ≤ C := by
    refine le_trans ?_ gap
    rw [show (4:ℕ) = 2+2 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right ((le_trans (by norm_num) w₀.big).trans
      (le_self_pow₀ w₀.one (by decide))) (sq_nonneg _)
  have c := (zero_le_one.trans (one_le_pow₀ w₀.one)).trans gap
  have h := pressure (x:=x) (y:=y) (v:=v) (A:=A) ⟨p.toThin,hi⟩ ⟨q.toThin,hj⟩ band c same
  apply block p q w₀ d jump b ret _ first last
  linarith only [h,mul_le_mul_of_nonneg_right t₀ q.pl.le]

end
end Voronoi.Beacons
