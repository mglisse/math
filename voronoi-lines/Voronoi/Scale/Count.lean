import Voronoi.Scale.Price
import Voronoi.Scale.Few
import Voronoi.Accounts.Count
import Voronoi.Receipts.Band

/-!
# Uniform estimates when a pair follows two length scales
-/

namespace Voronoi.Scale

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}
open Precision ShortPairs Powers

open Accounts

theorem count (pv : Current.Profile .height V) (pz : Tier.Rate .height 0 P.labels) (p₀ : Rising.Units P c ε η J 1) :
    ∃ h, Tier.Rate .height 2 h ∧ ∀ n, Guard.Pays (χ:=χ) (fun S => Ready S c J n) h := by
  obtain ⟨f,s,d⟩ := Ratios.paths pv pz p₀
  obtain ⟨w,u,q⟩ := Ratios.square (χ:=χ)
  obtain ⟨l,m,v⟩ := Receipts.valid (μ:=.height) (χ:=χ)
  obtain ⟨M,π,h,t,test⟩ := Platforms.angles P pz p₀.pos p₀.low
  let R := max 201 (20200/(ε/100000))
  have large : 201 ≤ R := le_max_left ..
  have step : 20100 < ε/100000*R := by
    have pe := p₀.pe
    have s := (div_le_iff₀' (by positivity : 0 < ε/100000)).mp (le_max_right 201 _ :
      20200/(ε/100000) ≤ R)
    exact lt_of_lt_of_le (by norm_num : (20100:ℝ) < 20200) s
  obtain ⟨D₀,r⟩ := Spatial.packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2)
  obtain ⟨D,pack⟩ := Spatial.packing (R3 × ℝ) 1600
  have a := h.add (.const 1)
  have pay := small u m (expense pv a t) D (rows pv a D₀)
  refine ⟨_,pay.mul s,?_⟩
  rintro n S ⟨a,t,b,x,y,z,g,o,o',o₁,o₂,w₀,B,G,H⟩
  let m₀ := length (V (levels S.n)) (M (levels S.n)+1) D₀
  have v₀ := B.earlyCarry (V (levels S.n)) p₀ G H q v (test (levels S.n)).2 large step r pack (le_refl m₀)
  exact d S a t _ G v₀

end
end Voronoi.Scale
