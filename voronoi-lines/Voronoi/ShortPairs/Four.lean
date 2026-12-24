import Voronoi.ShortPairs.Cost

/-!
# Four widely separated short chords cannot return to a common point
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths

namespace Leap

variable (b : Leap S a t K O i j x y)
include b

theorem early (mz : z ∈ i) (far : S.d i ≤ 2*length S i x z) :
    S.d i ≤ 4*S.r i*slope S i x z := by
  linarith only [far,(slope_size b.f.hit.mem x z).2,b.p.band_top b.f.hit.mem mz b.f.hit.left,
    mul_le_mul_of_nonneg_right b.f.thin b.f.pd.le,b.f.pd]

theorem axes (c : Leap S a t K O j k x y) (mz : z ∈ i) :
    ‖(S.L x).u-(S.L z).u‖ * angle S j k x ≤
      16*(slope S j x z+slope S k x z) := by
  have t : ‖(S.L x).u-(S.L z).u‖ ≤ 1 :=
    (b.p.tilt _ b.f.hit.mem _ b.f.hit.left _ mz).trans (by linarith only [b.f.thin])
  rcases (norm_nonneg ((S.L x).u-(S.L z).u)).eq_or_lt with h|h
  · rw [← h,zero_mul]
    unfold slope
    positivity
  have v := Bundle.axes (S.L x).unit (S.L z).unit one_pos h (by rw [one_mul]) t
    (norm_normal c.f.hit.mem c.f.hit.left) (norm_normal c.g.hit.mem c.g.hit.left)
    (b.p.normals _ c.f.hit.mem _ c.f.hit.left _ c.g.hit.mem _ c.g.hit.left)
  rwa [normal_orth,normal_orth,abs_zero,zero_add,add_zero,div_one] at v

/-- Only one earlier distant winner is needed. It may lose at both later centres. -/
theorem impossible (c : Leap S a t K O j k x y) : False := by
  obtain ⟨z,mz,far⟩ := Travel.distant b.f.hit.mem x
  have v := (mul_le_mul_of_nonneg_left (b.turn c)
    (norm_nonneg ((S.L x).u-(S.L z).u))).trans (b.axes c mz)
  have w := (gap_slope S i j x z).trans (add_le_add le_rfl v)
  linarith only [b.early mz far,b.late mz,(b.trans c).late mz,b.f.pd,
    mul_le_mul_of_nonneg_left w b.f.pr.le]

end Leap

theorem four (p : Setup S a t K) (e : Pin S a K O i x y) (f : Pin S a K O j x y)
    (g : Pin S a K O k x y) (h : Pin S a K O l x y)
    (d₀ : 100*K*length S i x y ≤ length S j x y)
    (d₁ : 1000000000*K*length S j x y ≤ length S k x y)
    (d₂ : 1000000000*K*length S k x y ≤ length S l x y) : False := by
  have b : Leap S a t K O j k x y := ⟨p,f,g,e.narrow f p d₀,d₁⟩
  exact b.impossible ⟨p,g,h,b.next,d₂⟩

end
end Voronoi.ShortPairs
