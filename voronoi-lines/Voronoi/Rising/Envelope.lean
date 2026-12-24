import Voronoi.Stations.Tasks
import Voronoi.Flight.Filter

/-!
# A spatial width increasing with the radius band
-/

namespace Voronoi.Rising

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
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
variable {H₀ h ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3} {B₀ : Stations.Data S.label}
variable {F₀ : Finset (Finset S.label)}

/-- Small contacts inside a much larger cluster cannot have much larger radius. -/
def Local {ι : Type} (K : ℝ) (M : Finset (Finset ι)) (r d : Finset ι → ℝ)
    (Q : Finset ι → ι → R3) :=
  ∀ i ∈ M, ∀ j ∈ M, K*r i ≤ r j → ∀ x ∈ i, ∀ y ∈ j,
    dist (Q i x) (Q j y) ≤ 16*d i → d i ≤ K*d j

abbrev Law (K : ℝ) (S : Sample R3 χ) := Local K S.M S.r S.d S.Q

theorem stable (K : ℝ) : Flight.Stable (χ:=χ) (Law K) := by
  constructor
  · intro S h I sub i m j l
    exact h _ (sub m) _ (sub l)
  intro S h N
  have eq : (Bundle.orient S N).Q = S.Q := funext fun _ => funext fun _ => Bundle.orient_Q _
  unfold Law
  rw [eq]
  exact h

/-- Only one chosen contact per mark is needed to evaluate the envelope. -/
structure Envelope (S : Sample R3 χ) (Q : Finset S.label → R3)
    (w : Finset S.label → ℝ) : Prop where
  actual : ∀ i ∈ S.M, ∃ x ∈ i, Q i = S.Q i x
  support : ∀ i ∈ S.M, ∃ j ∈ S.M, Guard.band S j ≤ Guard.band S i ∧
    w i = S.d j - dist (Q i) (Q j)/4
  cover : ∀ i ∈ S.M, ∀ j ∈ S.M, Guard.band S j ≤ Guard.band S i →
    S.d j - dist (Q i) (Q j)/4 ≤ w i

theorem envelope (S : Sample R3 χ) : ∃ Q w, Envelope S Q w := by
  obtain ⟨l,m⟩ := S.choose_role 0
  let Q := fun i => S.Q i (l i)
  let A := fun i => S.M.filter fun j => Guard.band S j ≤ Guard.band S i
  have ne (i) (mi : i ∈ S.M) : (A i).Nonempty :=
    ⟨i,mem_filter.mpr ⟨mi,le_rfl⟩⟩
  let f := fun i j => S.d j - dist (Q i) (Q j)/4
  choose! u mem high using fun i mi => exists_max_image (A i) (f i) (ne i mi)
  refine ⟨Q,fun i => f i (u i),fun _ h => ⟨_,(m _ h).1,rfl⟩,?_,?_⟩
  · exact fun i h => ⟨u i,(mem_filter.mp (mem _ h)).1,(mem_filter.mp (mem _ h)).2,rfl⟩
  exact fun i e j h g => high i e j (mem_filter.mpr ⟨h,g⟩)

namespace Envelope
variable (p : Envelope S Q₀ w)
include p

theorem size (mi : i ∈ S.M) : S.d i ≤ w i := by
  simpa only [dist_self,zero_div,sub_zero] using p.cover i mi i mi le_rfl

theorem positive (mi : i ∈ S.M) : 0 < w i := (S.positive_d _ mi).trans_le (p.size mi)

theorem spread (mi : i ∈ S.M) (mx : x ∈ i) : dist (Q₀ i) (S.Q i x) ≤ w i := by
  obtain ⟨z,hz,e⟩ := p.actual _ mi
  rw [e,dist_eq_norm]
  exact (Aspect.span mi mx hz).trans (p.size mi)

theorem smooth (mi : i ∈ S.M) (mj : j ∈ S.M) (b : Guard.band S j ≤ Guard.band S i) :
    w j ≤ w i + dist (Q₀ i) (Q₀ j)/4 := by
  obtain ⟨l,m,h,e⟩ := p.support _ mj
  linarith only [e,p.cover _ mi _ m (h.trans b),dist_triangle (Q₀ i) (Q₀ j) (Q₀ l)]

end Envelope

end
end Voronoi.Rising
