import Voronoi.Rising.Envelope

/-!
# What a jump of reported width implies
-/

namespace Voronoi.Rising

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3} {B₀ : Stations.Data S.label}
variable {F₀ : Finset (Finset S.label)}

/-- The order only tests pairs of contacts that stay close. -/
def Jumps (S : Sample R3 χ) (J K : ℝ) (w : Finset S.label → ℝ) :=
  ∀ i ∈ S.M, ∀ j ∈ S.M, 4*w i ≤ w j → ∀ x ∈ i, ∀ y ∈ j,
    dist (S.Q i x) (S.Q j y) ≤ w i → J*S.r i ≤ S.r j ∧ w i ≤ K*S.d j

namespace Envelope
variable (p : Envelope S Q₀ w)
include p

theorem increase (mi : i ∈ S.M) (mj : j ∈ S.M) (g : 4*w i ≤ w j)
    (hx : x ∈ i) (hy : y ∈ j) (u : dist (S.Q i x) (S.Q j y) ≤ w i) :
    Guard.band S i < Guard.band S j := by
  by_contra! h
  have t := dist_triangle (Q₀ i) (S.Q i x) (Q₀ j)
  have f := dist_triangle (S.Q i x) (S.Q j y) (Q₀ j)
  rw [dist_comm (S.Q j y)] at f
  linarith only [t,f,p.smooth mi mj h,p.spread mi hx,p.spread mj hy,u,g,p.positive mi]

variable (h : Law K S) (v : BandGap J S) (big : K ≤ J)
include h v big

/-- A later band and a nearby contact control the earlier width,
even if the mark giving that width is in a third band. -/
theorem force (mi : i ∈ S.M) (mj : j ∈ S.M) (a : Guard.band S i < Guard.band S j)
    (hx : x ∈ i) (hy : y ∈ j) (u : dist (S.Q i x) (S.Q j y) ≤ 8*w i) :
    w i ≤ K*S.d j := by
  obtain ⟨l,m,b,e⟩ := p.support _ mi
  obtain ⟨z,hz,r⟩ := p.actual _ m
  have lo : w i ≤ S.d l := by linarith only [e,dist_nonneg (x:=Q₀ i) (y:=Q₀ l)]
  refine lo.trans (h _ m _ mj
    ((mul_le_mul_of_nonneg_right big (S.positive_r _ m).le).trans (v _ m _ mj (b.trans_lt a)))
    _ hz _ hy ?_)
  rw [← r]
  have g := dist_triangle (Q₀ l) (Q₀ i) (S.Q j y)
  rw [dist_comm (Q₀ l) (Q₀ i)] at g
  linarith only [g,dist_triangle (Q₀ i) (S.Q i x) (S.Q j y),p.spread mi hx,u,e,lo,p.positive mi]

theorem jumps : Jumps S J K w := by
  intro i mi j mj g x hx y hy u
  have a := p.increase mi mj g hx hy u
  exact ⟨v _ mi _ mj a,p.force h v big mi mj a hx hy (by linarith only [u,p.positive mi])⟩

end Envelope

namespace Jumps
variable (p : Jumps S J K w)
include p

theorem sub (b : I ⊆ S.M) : Jumps (S.within I b) J K w :=
  fun _ m _ l => p _ (b m) _ (b l)

theorem shift (Z : R3) : Jumps (S.inUnits Z one_pos) J K w := by
  intro i mi j mj g x hx y hy
  rw [Bundle.translated_foot,Bundle.translated_foot,dist_sub_right]
  have r (k) : (S.inUnits Z one_pos).r k = S.r k := div_one _
  have d (k) : (S.inUnits Z one_pos).d k = S.d k := div_one _
  rw [r,r,d]
  exact p _ mi _ mj g _ hx _ hy

end Jumps

end
end Voronoi.Rising
