import Voronoi.StationRoots.Split
import Voronoi.Stations.Intervals

/-!
# Three families of groups from the pressure intervals
-/

namespace Voronoi.StationRoots

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps LocalKeys Tier Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P' : Angles (some d)} {A₀ : NormalRows.Scheme d M ξ K}
variable {P₀ : Stations.Data S.label} {p : Finset S.label → R3 × ℝ}
variable {M₀ F₀ : Finset (Finset S.label)}
variable {a₀ t₀ g₀ : Finset S.label → ℝ} {root : Finset S.label → Finset S.label}

variable (A₀ : NormalRows.Scheme d M ξ K) (cfg : StationRows.Setup d b J H G δ)
variable (pc : c ≤ δ) (s : Breadth.Setup c ε η R) (err : 10*η*H ≤ 1)
variable (wide : M ≤ Width.cut (P'.atQ 0)) (tiny : (P'.atQ 0).δ ≤ ξ) (low : 100*c ≤ (P'.atQ 0).δ)
include A₀ cfg pc s err wide tiny low

theorem prepared (l : 128000000*c ≤ 1) (threshold : Falling.threshold P'*c ≤ 1) :
    Guard.Bound (χ:=some d) (Stations.Prepared P' c η R) (Rate .height 1) := by
  refine BandCost.layers (grouped (A₀:=A₀) cfg pc s err wide tiny low) (Rate.const 3) ?_
  rintro S ⟨a,t,d,faces,u,h⟩
  have v := Paths.budget s.ph (by decide : 1 ≤ (1:ℕ))
  obtain ⟨r,m⟩ := Falling.Arranged.by_pressure (fun _ mi => Falling.strict_of_group d threshold mi)
    faces h
  refine ⟨Fin 3,r,(card_le_univ _).trans (by simp),?_⟩
  intro i mi
  obtain ⟨g,b,cross⟩ := m _ mi
  have sub : (S.piece r i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨a,t,g,Paths.unitCost η 1,⟨d.sub sub,s,l,v.1,v.2,fun _ x _ y => u _ (sub x) _ (sub y),?_⟩,b⟩
  intro j hj k hk eq
  unfold Stations.factor at cross
  exact cross _ hj _ hk eq

end
end Voronoi.StationRoots
