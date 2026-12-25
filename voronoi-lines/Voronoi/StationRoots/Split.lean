import Voronoi.StationRoots.Groups
import Voronoi.BandCost.Layers

/-!
# The same assignment works at single exponential cost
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

theorem grouped : Guard.Bound (χ:=some d) (Stations.Grouped P' c ε η R) (Rate .height 1) := by
  let W := fun S : Sample R3 (some d) => ∃ z : Finset S.label → Bool, ∀ i ∈ S.M,
    Roots M ξ c ε η R (S.piece z i) ∨ Stations.Borrowers c ε η R (S.piece z i)
  have both : Guard.Bound (χ:=some d) W (Rate .height 1) :=
    BandCost.pair (price A₀ cfg pc s) (StationLoans.price cfg pc s err) (fun _ u => u)
  obtain ⟨C,u⟩ := Lending.partition
  refine BandCost.layers both (Rate.const C) ?_
  rintro S ⟨a,t,g,δ,b,size⟩
  obtain ⟨r,β,k,cap,all⟩ := u S b
  refine ⟨β,k,cap,?_⟩
  intro j mj
  have q := all _ mj
  let I := (S.piece k j).M
  let z := fun i => decide (i = r i)
  refine ⟨z,?_⟩
  intro i _
  let U := ((S.piece k j).piece z i).M
  have sub : U ⊆ I := fun _ h => (mem_fiber.mp h).1
  have col (j) (u : j ∈ U) : z j = z i := (mem_fiber.mp u).2
  by_cases e : z i = true
  · exact .inl (roots q wide tiny sub (fun _ m => of_decide_eq_true ((col _ m).trans e)) low size)
  exact .inr (q.borrowers sub (fun _ m f => e ((col _ m).symm.trans (decide_eq_true f))))

end
end Voronoi.StationRoots
