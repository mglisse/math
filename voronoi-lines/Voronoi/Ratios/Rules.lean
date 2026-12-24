import Voronoi.Platforms.Prepared
import Voronoi.SoftTests.Input
import Voronoi.Precision.Square

/-!
# Reducing a hereditary condition on the aspect ratio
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

open Travel Travel.Rules

theorem rules (R₀ : Rule) (cost : ∀ V : ℕ → Motion χ, ∀ P : Angles χ,
    Current.Profile .height V → Tier.Rate .height 0 P.labels → ∀ c ε η J, Setup c ε η J →
    100*c ≤ (P.atQ 0).δ → 128000000*c ≤ 1 → 1000000*Width.cut (P.atQ 0)*c ≤ 1 →
    Guard.Bound (χ:=χ) (Framed R₀ c J) (Tier.Rate .height 2)) :
    Guard.Bound (χ:=χ) R₀.applies (Tier.Rate .height 2) := by
  obtain ⟨V,pv⟩ := Current.motion_for .height χ
  obtain ⟨P,pz⟩ := Current.angles_for .height χ
  let L := 1000000*Width.cut (P.atQ 0)
  have pl : 0 < L := by unfold L; linarith only [Width.pos_cut (P.atQ 0)]
  let c := min (min 1 (P.atQ 0).δ / 128000000) (1/L)
  have v := (P.atQ 0).pos
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨e,g⟩ := le_min_iff.mp
    (show 128000000*c ≤ min 1 (P.atQ 0).δ by
      linarith only [show c ≤ min 1 (P.atQ 0).δ / 128000000 from min_le_left ..])
  have tiny : L*c ≤ 1 := (le_div_iff₀' pl).mp (min_le_right ..)
  obtain ⟨ε,η,J,p⟩ := Setup.make pc (by linarith only [pc,e])
  have hi := Breadths.count pv pz (show 0 < c/64 by positivity)
  have lo := thin (directed p (cost V P pv pz c ε η J p (by linarith only [pc,g]) e tiny)) pc p.tiny
  refine lo.split hi ?_
  rintro S ⟨d,h,q,w⟩
  obtain ⟨a,m,b⟩ := measurements q
  have r : Realized R₀ S a (fun i => d i^2/h i) :=
    ⟨d,h,fun _ mi => ⟨(q _ mi).1,(b _ mi).1.symm,rfl⟩,w⟩
  let k := fun i => decide (64*a i ≤ c)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · left
    exact ⟨a,_,m.sub sub,r.sub sub,fun _ h =>
      of_decide_eq_true ((mem_fiber.mp h).2.trans z)⟩
  right
  intro j u
  have m₀ : ¬64*a j ≤ c := fun x => z ((mem_fiber.mp u).2.symm.trans (decide_eq_true x))
  obtain ⟨x,r,y,q,d⟩ := (m.band _ (sub u)).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [m₀]) (S.positive_d _ (sub u)).le

end
end Voronoi.Ratios
