import Voronoi.Descent.Data

/-!
# Two close visits force a small diameter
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

namespace Plan
variable (p : Plan S c ε η J K U w sign)
include p

theorem kp : 0 < K := zero_lt_one.trans_le p.one

theorem positive (mi : i ∈ S.M) : 0 < w i :=
  pos_of_mul_pos_right ((S.positive_d _ mi).trans_le (p.short _ mi)) p.setup.ph.le

theorem fit (mi : i ∈ S.M) : S.d i ≤ w i :=
  (p.short _ mi).trans (mul_le_of_le_one_left (p.positive mi).le p.setup.hc)

theorem cost : 4*K*ε ≤ 1 := by
  have a : 4*ε ≤ c := by linarith only [p.setup.small,p.setup.cube,p.setup.sq,p.setup.pe]
  linarith only [p.small,mul_le_mul_of_nonneg_left a p.kp.le]

theorem near (h : s ≤ ε*w i) (a : dist X Y ≤ 4*s) (mi : i ∈ S.M) :
    K*dist X Y ≤ w i := by
  linarith only [mul_le_mul_of_nonneg_right p.cost (p.positive mi).le,
    mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left h (by norm_num))) p.kp.le]

theorem move (mi : i ∈ S.M) (mj : j ∈ S.M) (lt : Guard.band S i < Guard.band S j)
    (hx : x ∈ i) (hy : x ∈ j) (near : K*dist (S.Q i x) (S.Q j x) ≤ w i) :
    Travel.Advance S i j x (sign i x) :=
  ⟨mi,mj,hx,hy,p.advance _ mi _ hx _ mj hy
    ((mul_le_mul_of_nonneg_right p.high (S.positive_r _ mi).le).trans (p.bands _ mi _ mj lt)) near⟩

theorem ordered (mi : i ∈ S.M) (mj : j ∈ S.M) (g : 4*w i ≤ w j)
    (hx : x ∈ i) (hy : y ∈ j) (u : ‖S.Q i x‖ ≤ 2*s) (v : ‖S.Q j y‖ ≤ 2*s)
    (h : s ≤ ε*w i) : Guard.band S i < Guard.band S j := by
  have a : dist (S.Q i x) (S.Q j y) ≤ 4*s := by
    rw [dist_eq_norm]
    linarith only [u,v,norm_sub_le (S.Q i x) (S.Q j y)]
  exact p.jump _ mi _ mj g _ hx _ hy ((le_mul_of_one_le_left dist_nonneg p.one).trans
    (p.near h a mi))

theorem tiny (mi : i ∈ S.M) (mj : j ∈ S.M) (g : 4*w i ≤ w j)
    (hx : x ∈ i) (hy : x ∈ j) (u : ‖S.Q i x‖ ≤ s) (v : ‖S.Q j x‖ ≤ s)
    (h : s ≤ ε*w i) :
    ∀ z ∈ i, ‖S.Q i z‖ ≤ 2*s := by
  have a : dist (S.Q i x) (S.Q j x) ≤ 2*s := by
    rw [dist_eq_norm]
    linarith only [u,v,norm_sub_le (S.Q i x) (S.Q j x)]
  have l := (norm_nonneg _).trans u
  have lt := p.ordered mi mj g hx hy (u.trans (by linarith only [l] : s ≤ 2*s))
    (v.trans (by linarith only [l])) h
  have b := p.move mi mj lt hx hy (p.near h (by linarith only [a,l]) mi)
  have f : |Travel.step S i j x| ≤ 2*s := by
    rw [dist_comm,dist_eq_norm,Travel.travel,norm_smul,(S.L x).unit,mul_one,Real.norm_eq_abs] at a
    exact a
  have e : Travel.orient (sign i x) (Travel.step S i j x) ≤ 2*s := by
    unfold Travel.orient
    split
    · exact (le_abs_self _).trans f
    exact (neg_le_abs _).trans f
  intro z hz
  linarith only [u,e,b.amount,l,Aspect.span mi hx hz,norm_le_norm_sub_add (S.Q i z) (S.Q i x)]

end Plan

end
end Voronoi.Descent
