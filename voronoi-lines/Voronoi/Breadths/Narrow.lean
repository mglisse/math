import Voronoi.Breadths.Track

/-!
# Choosing a small patch of normal directions
-/

namespace Voronoi.Breadths

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Breadth Bundle ContactOrder
open Ribbon (Edges Rows)
variable {ε τ : ℝ}

theorem narrow (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (a : 0 < τ) (p : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) (l : 1000*c ≤ τ^2) (u : 200*c ≤ τ) :
    Guard.Bound (χ:=χ) (Narrow τ c) (Rate μ 2) := by
  refine by_normals p (started pv pz p g) (fun _ x => x.2.2) ?_
  rintro S ⟨q,f,t⟩ I sub cap bands
  have align : Aligned (S.within I sub) c :=
    fun _ m _ b _ n _ d => f _ (sub m) _ b _ (sub n) _ d
  refine ⟨align,cap,bands,?_,far (fun _ m => q _ (sub m)) align a p.pos l u⟩
  intro j m
  change S.d j ≤ c*S.r j
  linarith only [t j (sub m),S.positive_d _ (sub m)]

end
end Voronoi.Breadths
