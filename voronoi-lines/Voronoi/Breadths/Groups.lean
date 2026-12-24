import Voronoi.Breadths.Cost

/-!
# Using the radius test within each group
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
open Ribbon
variable {D : ℕ}

theorem grouped (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (pv : Current.Profile μ V) (s : Rate μ 0 x) (l : Rate μ 1 y)
    (outer : Rate μ 2 (fun h => u h h)) (inner : Rate μ 2 g) :
    Guard.Bound (χ:=χ) (fun S => ∃ T : R3 → E, ∃ w z j,
      RadiusPlan S T w (x (levels S.n)) (y (levels S.n)) m R (u (levels S.n)) g ∧ Places S T w z j) (Rate μ 2) := by
  let K := 4000*max 1 R+1
  have gap : 4000*max 1 R < K := lt_add_one _
  obtain ⟨D,pck⟩ := Spatial.packing (E × ℝ) (8*K+2)
  obtain ⟨f₀,v,pay⟩ := stacked D m pv s l outer inner
  refine ⟨f₀,v,?_⟩
  rintro S ⟨T,w,z,u,p,h⟩
  let V := V (levels S.n)
  let n := 2*(V.need+x (levels S.n))+1
  letI : DecidableEq (E × ℝ) := Classical.typeDecidableEq _
  let b := y (levels S.n)
  let y := reprPt T w z u
  obtain ⟨r,inj,lim⟩ := Orders.spatial S.rank_size (by unfold K; positivity : 0 < K) pck
    (b:=n) (w:=y) (M:=S.M)
    (fun _ l A => h.tally l p.task gap V (Nat.lt_succ_self _) A)
  apply pay S
  suffices c : ∀ k ∈ S.M.image (r ∘ y),
      Cover (fun Y => Schedule Y b (g (levels S.n))) m (group S (r ∘ y) k) by
    obtain ⟨e,h,w⟩ := stack (S:=S) lim c
    exact ⟨e,h,fun I s ne u => w I s ne u⟩
  intro k hk
  let Y := group S (r ∘ y) k
  obtain ⟨i,hi,eq⟩ := mem_image.mp hk
  have sub : Y.M ⊆ S.M := filter_subset _ _
  have sub₀ : Y.M ⊆ (S.piece y i).M := by
    intro j m
    obtain ⟨l,e⟩ := mem_filter.mp m
    exact mem_fiber.mpr ⟨l,inj (mem_image_of_mem _ l) (mem_image_of_mem _ hi) (e.trans eq.symm)⟩
  obtain ⟨⟨d,pos,t⟩,reach⟩ := h.leaf hi
  exact p.leaf _ sub (z (u i)) ⟨d,pos,fun _ m => t _ (sub₀ m)⟩ (fun _ m => reach _ (sub₀ m))

end
end Voronoi.Breadths
