import Voronoi.Descent.Inner
import Voronoi.Rising.Count

/-!
# Large reports from strictly earlier radius bands
-/

namespace Voronoi.Descent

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
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

structure Params (c ε η J K H : ℝ) : Prop extends Setup c ε η J where
  pk : 1 ≤ K
  smallK : K*c ≤ 1
  bands : K ≤ J
  enough : K ≤ H
  margin : 1 ≤ η*H

theorem params (pk : 1 ≤ K) : ∃ c ε η J H, Params c ε η J K H := by
  let c := min (1/1000) (1/K)
  have kp := zero_lt_one.trans_le pk
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨ε,η,J,d⟩ := Setup.make pc (by linarith only [show c ≤ 1/1000 from min_le_left ..])
  have g : Setup c ε η (max J K) :=
    {d with band := d.band.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))}
  exact ⟨c,ε,η,max J K,max K (1/η),g,pk,(le_div_iff₀' kp).mp (min_le_right ..),
    le_max_right ..,le_max_left ..,(div_le_iff₀' d.ph).mp (le_max_right ..)⟩

def offer (S : Sample R3 χ) (Q : Finset S.label → R3) (i k : Finset S.label) :=
  S.d k - dist (Q i) (Q k)/32

def Large (S : Sample R3 χ) (Q : Finset S.label → R3) (H : ℝ) (i : Finset S.label) :=
  ∃ k ∈ S.M, Guard.band S k < Guard.band S i ∧ H*S.d i ≤ offer S Q i k

def Contact (S : Sample R3 χ) (Q : Finset S.label → R3) :=
  ∀ i ∈ S.M, ∃ x ∈ i, Q i = S.Q i x

namespace Params
variable (p : Params c ε η J K H)
include p

theorem one : 1 ≤ H := p.pk.trans p.enough
theorem posH : 0 < H := zero_lt_one.trans_le p.one

theorem ordinary (e : Contact S Q₀) (sub : I ⊆ S.M)
    (low : ∀ i ∈ I, ¬Large S Q₀ H i) : Rising.Law (4*H) (S.within I sub) := by
  intro i mi j mj r x hx y hy d
  change 4*H*S.r i ≤ S.r j at r
  change dist (S.Q i x) (S.Q j y) ≤ 16*S.d i at d
  have a := sub mi
  have b := sub mj
  have lt : Guard.band S i < Guard.band S j := by
    have q := S.positive_r _ a
    exact Plateaus.bands q (by linarith only [r,q,mul_le_mul_of_nonneg_right p.one q.le])
  by_contra! h
  change 4*H*S.d j < S.d i at h
  have u := mul_le_mul_of_nonneg_right p.one (S.positive_d _ b).le
  obtain ⟨z,hz,g⟩ := e _ a
  obtain ⟨v,hv,f⟩ := e _ b
  refine low _ mj ⟨i,a,lt,?_⟩
  rw [offer,g,f,dist_comm (S.Q j v)]
  have l := dist_triangle (S.Q i z) (S.Q i x) (S.Q j v)
  have m := dist_triangle (S.Q i x) (S.Q j y) (S.Q j v)
  have n₀ := Aspect.span a hx hz
  have n₁ := Aspect.span b hv hy
  rw [← dist_eq_norm] at n₀ n₁
  linarith only [u,h,l,m,n₀,n₁,d,S.positive_d _ b]

end Params

end
end Voronoi.Descent
