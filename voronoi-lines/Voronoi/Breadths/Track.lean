import Voronoi.Breadths.Enlarged

/-!
# Summing the two possible widths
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

theorem tracked (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (p : Setup c ε η J) (g : 100*c ≤ (P.atQ 0).δ)
    {Q : Sample R3 χ → Prop} (d : ∀ (S : Sample R3 χ), Q S → Track S c ε η J n) : Guard.Bound (χ:=χ) Q (Rate μ 2) := by
  obtain ⟨m,f,s,t⟩ := pinned pz p g n
  refine (original pv pz s t).split (enlarged pv p s t) ?_
  intro S h
  obtain ⟨w,tag,val,φ,v⟩ := d S h
  let r := fun i => decide (S.d i = w i)
  refine ⟨r,?_⟩
  intro i _
  have sub : (S.piece r i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (m : j ∈ (S.piece r i).M) : r j = r i := (mem_fiber.mp m).2
  by_cases e : r i = true
  · exact .inl ⟨w,tag,val,φ,v.sub sub,fun _ l => of_decide_eq_true ((eq _ l).trans e)⟩
  exact .inr ⟨w,tag,val,φ,v.sub sub,fun j l => (v.kind _ (sub l)).resolve_left
    (fun z => e ((eq j l).symm.trans (decide_eq_true z)))⟩

theorem started (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (p : Setup c ε η J) (g : 100*c ≤ (P.atQ 0).δ) :
    Guard.Bound (χ:=χ) (Start c J) (Rate μ 2) := by
  obtain ⟨n,d⟩ := begin_course p
  exact tracked pv pz p g d

end
end Voronoi.Breadths
