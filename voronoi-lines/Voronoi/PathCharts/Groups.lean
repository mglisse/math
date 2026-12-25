import Voronoi.PathCharts.Data

/-!
# The framed sample can use the measurements from the cluster
-/

namespace Voronoi.PathCharts

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Soft
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {a t a₀ t₀ : Finset S.label → ℝ} {D₀ : S.label → Prop}
variable {p : LongStars.Setup d (1/20) R η}
variable {Φ : DiameterRows.Scheme d}

theorem unique (m : Measurements S a t) (v : Measurements S a₀ t₀)
    {i} (mem : i ∈ S.M) : a i ≤ a₀ i := by
  obtain ⟨x,l,y,r,e⟩ := (m.band _ mem).1
  apply le_of_mul_le_mul_right _ (S.positive_d i mem)
  simpa only [one_mul] using e.trans ((v.band _ mem).2 _ l _ r)

theorem measured (m : Measurements S a t) (v : Group S ξ 0 a₀ t₀) :
    Group S ξ 0 a t := by
  refine ⟨m,?_,v.dir,?_,v.cap,v.bands⟩
  · intro i l
    linarith only [v.small _ l,unique m v.toMeasurements l]
  intro i l x f y k
  linarith only [v.near i l x f y k,unique v.toMeasurements m l]

theorem setup (g : Group S ξ 0 a t) (k : 1 ≤ K) (l : 1000000000*ξ ≤ 1) :
    ShortPairs.Setup S a t K :=
  ⟨g.toMeasurements,k,g.near,fun _ m _ b _ n _ u =>
    (g.cap _ m _ b _ n _ u).trans (by linarith only [l])⟩

theorem thin (g : Group S ξ 0 a t) (u : Soft.scale B*ξ ≤ 1) (pb : 0 < B) :
    ∀ i ∈ S.M, Soft.scale B*a i ≤ 1 := by
  intro i m
  have ps : 0 < Soft.scale B := by unfold Soft.scale; positivity
  linarith only [mul_le_mul_of_nonneg_left (g.small _ m) ps.le,u]

end
end Voronoi.PathCharts
