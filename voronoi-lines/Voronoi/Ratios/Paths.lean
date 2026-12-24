import Voronoi.Ratios.Rows
import Voronoi.Platforms.Angles
import Voronoi.Receipts.Branches

/-!
# Bounding the price of a path through the length classes
-/

namespace Voronoi.Ratios

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Cost Rate)
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}

open Powers (Carry earlyPlaced)

theorem paths (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Tier.Rate .height 2 f ∧ ∀ (S : Sample R3 χ) a t l, Paths.Group S c J a t → Carry S t l →
      S.M.card ≤ (support S.M).card * ((l+1)*f (levels S.n)) := by
  obtain ⟨n,g,h,t,test⟩ := Platforms.angles P pz p.pos p.low
  let R := max 201 (20200/(ε/100000))
  have large : 201 ≤ R := le_max_left ..
  have step : 20100 < ε/100000*R := by
    have pe := p.pe
    have s := (div_le_iff₀' (by positivity : 0 < ε/100000)).mp (le_max_right 201 _ :
      20200/(ε/100000) ≤ R)
    exact lt_of_lt_of_le (by norm_num : (20100:ℝ) < 20200) s
  obtain ⟨D,r⟩ := Spatial.packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2)
  obtain ⟨k,s⟩ := Spatial.packing (R3 × ℝ) 32
  have a := h.add (.const 1)
  have pay := Receipts.toll (k*2) (rows pv a D) (expense pv a t) (.const 1)
  refine ⟨_,pay,?_⟩
  intro S a t b G d
  let V := V (levels S.n)
  let n := n (levels S.n)
  let g := g (levels S.n)
  let l := length V (n+1) D
  have x := earlyPlaced V p G d (test (levels S.n)).2 large step r (le_refl l) s
  exact x.trans (Nat.mul_le_mul_left _ (by simpa only [mul_one] using
    (Branches.linear (m:=l) (h:=levels S.n) (D:=Early.cost V (Powers.expense V (n+1) g) (levels S.n))
      (F:=k*2) (K:=1) (L:=b))))

end
end Voronoi.Ratios
