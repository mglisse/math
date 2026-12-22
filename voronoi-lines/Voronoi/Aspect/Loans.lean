import Voronoi.Aspect.Grid

/-!
# Packing with reciprocal spatial and angular scales
-/

namespace Voronoi.Aspect

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {z z' : S.label}
open Breadth
open Bundle (stretch expanded projection station_step measured translate perpendicular)
variable {m l₀' : ℕ}

theorem of_uses (pt : 0 < θ) (p : 0 < η) (s : η ≤ 1) (m : i ∈ S.M) (l : j ∈ S.M)
    (b : Guard.band S j = Guard.band S i) (a : Uses (cloud S N θ) S.d (η/8) i j) :
    Loan S N θ η (S.d j) i j := by
  rcases a with rfl|⟨d,y,hy,t⟩
  · have u := mul_pos p (S.positive_d _ m)
    refine ⟨m,rfl,rfl,le_rfl,.inl rfl,fun x hx => ⟨x,hx,?_⟩⟩
    rw [dist_self,sub_self,norm_zero,mul_zero]
    exact ⟨u.le,u.le⟩
  have v := S.positive_d _ m
  have w := S.positive_d _ l
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  refine ⟨l,b,rfl,by linarith only [v,d,mul_le_mul_of_nonneg_right s w.le],
    .inr (by linarith only [d,v]),?_⟩
  intro x hx
  have e := t (datum S N θ i x) (mem_image_of_mem _ hx)
  rw [datum_dist pt b.symm] at e
  have r := max_le_iff.mp e
  refine ⟨z,hz,by linarith only [r.1,mul_pos p w],?_⟩
  linarith only [r.2,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (radius_ends m).2 pt.le)
    (norm_nonneg (normal S i x-normal S j z))]

theorem loans (p : 0 < η) (s : η ≤ 1) (a : 0 < B) :
    ∃ n, ∀ (S : Sample R3 χ) (N : R3) (θ c : ℝ), Beam S N θ c → θ ≤ 1 →
      ∃ w, ∃ tag : Keys S n, Loans S N θ η B w tag := by
  obtain ⟨k,co⟩ := Spatial.packing ((R3 × R3) × R3) 8
  let K := 16*B/(η/8)
  have kp : 0 ≤ K := by unfold K; positivity
  obtain ⟨d,more⟩ := Spatial.packing ((R3 × R3) × R3) (K+6)
  have u : 16*B ≤ K*(η/8) := (div_le_iff₀ (by positivity : 0 < η/8)).mp le_rfl
  let e := Fintype.equivFin (Hue k d)
  refine ⟨Fintype.card (Hue k d),fun S N θ c g tg => ?_⟩
  have pt := g.pt
  have h (i) (m : i ∈ S.M) : (cloud S N θ i).Nonempty := by
    obtain ⟨x,hx,_⟩ := (S.s.mark _ m).attained
    exact ⟨_,mem_image_of_mem (datum S N θ i) hx⟩
  obtain ⟨r,c,t,z⟩ := reserve_bands co more (by positivity : 0 < η/8)
    (by linarith only [s]) kp u (cloud S N θ) S.d S.M (Guard.band S) h S.positive_d (fun _ m => cloud_size g tg m)
  refine ⟨S.d ∘ r,fun i x => e (c i (datum S N θ i x)),?_,?_⟩
  · intro i m
    obtain ⟨l,b,d⟩ := t i m
    exact ⟨r i,of_uses pt p s m l b d⟩
  intro i m j v b high x hx y hy d
  change 16384*S.d (r i) < η*S.d (r j) at high
  have l := z _ m _ v b (by linarith only [high]) (datum S N θ i x)
    (mem_image_of_mem _ hx) (datum S N θ j y) (mem_image_of_mem _ hy) (e.injective d)
  rw [datum_dist pt b] at l
  exact l.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (radius_ends m).1 pt.le) (norm_nonneg _)))

end
end Voronoi.Aspect
