import Voronoi.Rising.Units

/-!
# Within one range of reported widths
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

variable {p : Units P c ε η J K}

def Large (K : ℝ) (S : Sample R3 χ) (w : Finset S.label → ℝ) (i : Finset S.label) :=
  4*K*S.d i ≤ w i

namespace Units
variable (p : Units P c ε η J K) (h : Group S c J a t)
include p h

theorem single (l : Law K S) (e : Envelope S Q₀ w)
    (mi : i ∈ S.M) (mj : j ∈ S.M) (far : 10000000000000000*S.r i ≤ S.r j)
    (big : Large K S w j) (u : w j ≤ 2*w i) (hx : x ∈ i) (hy : y ∈ j)
    (near : dist (S.Q i x) (S.Q j y) ≤ 8*w i) : False := by
  have g : Guard.band S i < Guard.band S j := by
    rcases lt_trichotomy (Guard.band S i) (Guard.band S j) with a|a|a
    · exact a
    · linarith only [far,within_band mj mi a.symm,S.positive_r _ mi]
    linarith only [far,h.bands _ mj _ mi a,mul_le_mul_of_nonneg_right p.large
      (S.positive_r _ mj).le,S.positive_r _ mi,S.positive_r _ mj]
  unfold Large at big
  linarith only [big,e.force l h.bands p.banded mi mj g hx hy near,u,e.positive mi]

theorem terminal (l : Law K S) (e : Envelope S Q₀ w) (cap : Cap S U)
    (sub : I ⊆ S.M) (pd : 0 < D) (band : ∀ i ∈ I, w i ∈ Set.Icc D (2*D))
    (fit : ∀ i ∈ I, ∀ x ∈ i, dist (S.Q i x) Z ≤ 2*w i)
    (same : ∀ i ∈ I, ∀ j ∈ I, Large K S w i → Large K S w j) :
    Travel.Range (P.atQ (levels S.n)) (S.within I sub) (base P*(2*D)) (2*D) U := by
  let Y := S.within I sub
  have short (i) (mi : i ∈ I) : S.d i ≤ 2*D := (e.size (sub mi)).trans (band _ mi).2
  have pos : 0 < 2*D := by positivity
  refine ⟨?_,⟨cap.unit,fun _ m => cap.near _ (sub m)⟩,pos,le_rfl,short,?_,?_⟩
  · by_cases a₀ : ∃ i ∈ I, Large K S w i
    · obtain ⟨i,mi,v⟩ := a₀
      intro j mj x hx
      refine ⟨false,?_⟩
      intro k visit
      have mk : k ∈ I := visit.last
      have u : w k ≤ 2*w j := by linarith only [(band _ mj).1,(band _ mk).2]
      refine (p.single h l e (sub mj) (sub mk) visit.far (same _ mi _ mk v) u hx visit.b ?_).elim
      have d := dist_triangle_right (S.Q j x) (S.Q k x) Z
      linarith only [d,fit _ mj _ hx,fit _ mk _ visit.b,u,e.positive (sub mj)]
    have r : Window (P.atQ 0) Y (base P*(2*D)) (2*D) c a t := by
      refine ⟨h.toMeasurements.sub sub,pos,le_rfl,short,fun _ m => h.small _ (sub m),?_⟩
      intro i mi
      have hi : w i ≤ 4*K*S.d i := le_of_not_ge (fun a => a₀ ⟨i,mi,a⟩)
      exact le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (band _ mi).1 (by norm_num)) (positive P).le)
        (p.budget (S:=S) (w:=w) h (sub mi) hi)
    exact (r.thin (fun _ m => h.near _ (sub m))).strides
  · intro j m k b r
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [p.large])
      (S.positive_r _ (sub m)).le) (h.bands j (sub m) k (sub b) r)
  intro j m x hx k b y hy
  exact (h.cap j (sub m) x hx k (sub b) y hy).trans
    (show c ≤ (P.atQ 0).δ/8 by linarith only [p.pos,p.low])

end Units

end
end Voronoi.Rising
