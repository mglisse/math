import Voronoi.PathCharts.Buy

/-!
# Assembling a chart on a subfamily with consistent partners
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

theorem build (s : LongStars.Settings p B A H D ξ) (b : Soft.Parameters K B η) (z : Soft.scale B*ξ ≤ 1)
    (x : Patch S D₀ a K η B) (g : Group S ξ 0 a t) {I} (l : I ⊆ S.M)
    (f : Facing (S.within I l) D₀ a K) : Framed K η B ξ (S.within I l) :=
  ⟨D₀,a,t,⟨x.sub l,setup (g.sub l) b.pk s.thin,s.limits (g.sub l),thin (g.sub l) z b.pb,f⟩,
    g.sub l⟩

def PatchesIn (K η B ξ : ℝ) (S : Sample R3 (some d)) :=
  ∃ D₀ a t, Patch S D₀ a K η B ∧ Group S ξ 0 a t

theorem merged (u : Patches K η B S) (v : ThinSamples.Framed Φ ξ S) :
    PatchesIn K η B ξ S := by
  obtain ⟨D₀,a,t,x,g⟩ := u
  obtain ⟨_,u,w,r⟩ := v
  exact ⟨D₀,a,t,x,measured g r⟩

end
end Voronoi.PathCharts
