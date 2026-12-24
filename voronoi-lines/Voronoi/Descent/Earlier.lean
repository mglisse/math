import Voronoi.Descent.Claims

/-!
# The maximal report from a strictly earlier band
-/

namespace Voronoi.Descent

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
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

structure Report (S : Sample R3 χ) (H : ℝ) (Q : Finset S.label → R3)
    (I : Finset (Finset S.label)) (w : Finset S.label → ℝ) : Prop where
  sub : I ⊆ S.M
  actual : Contact S Q
  high : ∀ i ∈ I, H*S.d i ≤ w i
  support : ∀ i ∈ I, ∃ k ∈ S.M, Guard.band S k < Guard.band S i ∧ w i = offer S Q i k
  low : ∀ i ∈ I, ∀ k ∈ S.M, Guard.band S k < Guard.band S i → offer S Q i k ≤ w i

theorem report (e : Contact S Q₀) (sub : I ⊆ S.M)
    (high : ∀ i ∈ I, Large S Q₀ H i) : ∃ w, Report S H Q₀ I w := by
  let A := fun i => S.M.filter fun j => Guard.band S j < Guard.band S i
  have ne (i) (mi : i ∈ I) : (A i).Nonempty := by
    obtain ⟨k,m,g,_⟩ := high _ mi
    exact ⟨k,mem_filter.mpr ⟨m,g⟩⟩
  choose! u mem best using fun i mi => exists_max_image (A i) (offer S Q₀ i) (ne i mi)
  refine ⟨fun i => offer S Q₀ i (u i),sub,e,?_,?_,?_⟩
  · intro i mi
    obtain ⟨k,m,g,l⟩ := high _ mi
    exact l.trans (best _ mi _ (mem_filter.mpr ⟨m,g⟩))
  · exact fun i h => ⟨u i,(mem_filter.mp (mem _ h)).1,(mem_filter.mp (mem _ h)).2,rfl⟩
  exact fun _ e _ m g => best _ e _ (mem_filter.mpr ⟨m,g⟩)

namespace Report
variable (p : Report S H Q₀ I w) (g : Params c ε η J K H)
include p g

theorem fit (mi : i ∈ I) : S.d i ≤ w i :=
  (le_mul_of_one_le_left (S.positive_d _ (p.sub mi)).le g.one).trans (p.high _ mi)

theorem short (mi : i ∈ I) : S.d i ≤ η*w i := by
  have a := mul_le_mul_of_nonneg_right g.margin (S.positive_d _ (p.sub mi)).le
  linarith only [a,mul_le_mul_of_nonneg_left (p.high _ mi) g.ph.le]

theorem spread (mi : i ∈ I) (mx : x ∈ i) : dist (Q₀ i) (S.Q i x) ≤ w i := by
  obtain ⟨z,hz,e⟩ := p.actual _ (p.sub mi)
  rw [e,dist_eq_norm]
  exact (Aspect.span (p.sub mi) mx hz).trans (p.fit g mi)

theorem jump (mi : i ∈ I) (mj : j ∈ I) (h : 4*w i ≤ w j)
    (hx : x ∈ i) (hy : y ∈ j) (u : dist (S.Q i x) (S.Q j y) ≤ w i) :
    Guard.band S i < Guard.band S j := by
  by_contra! deny
  obtain ⟨l,m,b,e⟩ := p.support _ mj
  have f := p.low _ mi _ m (b.trans_le deny)
  have t := dist_triangle (Q₀ i) (S.Q i x) (Q₀ j)
  have r := dist_triangle (S.Q i x) (S.Q j y) (Q₀ j)
  rw [dist_comm (S.Q j y)] at r
  unfold offer at e f
  linarith only [e,f,dist_triangle (Q₀ i) (Q₀ j) (Q₀ l),p.spread g mi hx,p.spread g mj hy,
    t,r,h,u,p.fit g mi,S.positive_d _ (p.sub mi)]

theorem payer (v : BandGap J S) (mi : i ∈ I) :
    ∃ k, Drop S K k i ∧ w i ≤ S.d k := by
  obtain ⟨k,m,b,e⟩ := p.support _ mi
  unfold offer at e
  have low : w i ≤ S.d k := by linarith only [e,dist_nonneg (x:=Q₀ i) (y:=Q₀ k)]
  obtain ⟨z,hz,r⟩ := p.actual _ m
  obtain ⟨x,hx,t⟩ := p.actual _ (p.sub mi)
  have d := S.positive_d _ (p.sub mi)
  refine ⟨k,⟨m,p.sub mi,?_,?_,z,hz,x,hx,?_⟩,low⟩
  · exact (mul_le_mul_of_nonneg_right g.bands (S.positive_r _ m).le).trans (v _ m _ (p.sub mi) b)
  · exact (mul_le_mul_of_nonneg_right g.enough d.le).trans ((p.high _ mi).trans low)
  rw [← r,← t,dist_comm]
  linarith only [e,p.fit g mi,d]

theorem plan (v : BandGap J S) (r : Rule K S) (cap : Travel.Cap S U) :
    Prepared c ε η J K (S.within I p.sub) := by
  have choose (i) (mi : i ∈ I) (x) (hx : x ∈ i) : ∃ b, TravelAt S K (w i) i x b := by
    obtain ⟨k,a,u⟩ := p.payer g v mi
    obtain ⟨b,t⟩ := r _ _ a _ hx
    exact ⟨b,fun _ l h z d => t _ l h z (d.trans u)⟩
  choose! sign m using choose
  exact ⟨U,w,sign,g.toSetup,g.pk,g.smallK,g.bands,⟨cap.unit,fun _ e => cap.near _ (p.sub e)⟩,
    fun _ e _ t => v _ (p.sub e) _ (p.sub t),fun _ e => p.short g e,
    fun _ e _ t h _ x _ y => p.jump g e t h x y,
    fun _ e _ x _ z => m _ e _ x _ (p.sub z)⟩

end Report

end
end Voronoi.Descent
