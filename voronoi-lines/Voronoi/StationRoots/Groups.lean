import Voronoi.StationRoots.Price

/-!
# Why the largest diameter in a group works for every root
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

theorem roots (d₀ : Stations.Kept S c ε η R μ a₀ t₀ g₀ M₀ root)
    (wide : M ≤ Width.cut (P'.atQ 0)) (tiny : (P'.atQ 0).δ ≤ ξ) (l : F₀ ⊆ M₀) (fixed : ∀ i ∈ F₀, i = root i)
    (low : 100*c ≤ (P'.atQ 0).δ) (size : Windows.Sized P' S t₀ g₀) :
    Roots M ξ c ε η R (S.within F₀ (l.trans d₀.inside)) := by
  obtain ⟨r,v,high⟩ := Windows.extreme S g₀ S.d
  have u := l.trans d₀.inside
  let w := S.d ∘ r
  have fit (i) (mi : i ∈ F₀) : S.d i ≤ w i ∧ w i ≤ t₀ i := by
    refine ⟨high _ (u mi),?_⟩
    have m := v.mem _ (u mi)
    have h := (size.high _ m).trans ((v.band _ (u mi)).trans_le (size.low _ (u mi)))
    change S.d (r i) ≤ t₀ i
    linarith only [h,mul_le_mul_of_nonneg_right (Width.pos_cut (P'.atQ 0))
      (S.positive_d _ m).le,S.positive_d _ m]
  have ord (i) (mi : i ∈ F₀) (j) (mj : j ∈ F₀) (e : 2*w i ≤ w j) :
      g₀ (root i) < g₀ (root j) := by
    rw [← fixed _ mi,← fixed _ mj]
    exact d₀.toOrdinary.group_order v (u mi) (u mj) e
  obtain ⟨B,h,v₀,_⟩ := d₀.report l fit (fun _ m =>
    .inl ⟨fixed _ m,congrArg t₀ (fixed _ m)⟩) ord
  refine ⟨B,h,?_⟩
  rw [v₀]
  intro F s b e
  obtain ⟨D,T,U,q,y⟩ := d₀.toOrdinary.terminal low size v high u F s b e
  have big : M ≤ Width.cut (P'.atQ (levels S.n)) := wide
  refine ⟨D,U,T,q,y.strides,y.cap,y.pos,?_,y.short,?_,?_,y.bands⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big
      (by norm_num : (0:ℝ) ≤ 1000000)) y.pos.le).trans y.cost
  · intro i mi
    rw [← q _ mi]
    have m := v.mem _ (u (s mi))
    have ht := (size.high _ m).trans ((v.band _ (u (s mi))).trans_le (size.low _ (u (s mi))))
    have a := d₀.toMeasurements.short (u (s mi))
    rw [d₀.size _ (u (s mi))] at a
    have low' : t₀ i ≤ 2*S.r i := by
      apply le_of_mul_le_mul_right _ (d₀.pa _ (u (s mi)))
      linarith only [a]
    change 100000*S.d (r i) ≤ S.r i
    linarith only [ht,low',mul_le_mul_of_nonneg_right (Width.pos_cut (P'.atQ 0))
      (S.positive_d _ m).le,S.positive_d _ m]
  intro i mi x hx j mj z hz
  apply (y.common _ mi _ hx _ mj _ hz).trans
  change (P'.atQ 0).δ/8 ≤ min ξ (1/8)
  exact le_min (by linarith only [tiny,(P'.atQ 0).pos]) (by linarith only [(P'.atQ 0).small])

end
end Voronoi.StationRoots
