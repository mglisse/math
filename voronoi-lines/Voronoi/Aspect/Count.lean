import Voronoi.Aspect.Caps
import Voronoi.Short.Marks

/-!
# The cost is uniform over the chosen ratio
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

theorem all_bands (V : Motion χ) (P : Angles χ) (a : 0 < τ) :
    Guard.Bound (χ:=χ) (fun S => ∃ a : ℝ, 0 < a ∧ Band S τ a) := by
  let c := min (min 1 (P.atQ 0).δ) τ / 128000000
  have v := (P.atQ 0).pos
  have pc : 0 < c := by unfold c; positivity
  have b : 128000000*c ≤ min (min 1 (P.atQ 0).δ) τ := by unfold c; linarith
  obtain ⟨l,u⟩ := le_min_iff.mp b
  obtain ⟨e,g⟩ := le_min_iff.mp l
  obtain ⟨ε,η,J,p⟩ := Setup.make pc (by linarith only [pc,e])
  have hi := all_breadths V P (show 0 < τ*(c/64) by positivity)
  have lo := thin (pointed V P p (by linarith only [pc,g]) u)
  obtain ⟨f,s,t⟩ := lo.either hi
  refine ⟨f,s,?_⟩
  rintro S ⟨z,h,b⟩
  apply t
  rcases le_total (64*z) c with m|m
  · exact .inl ⟨z,h,m,b⟩
  right
  intro i l
  obtain ⟨x,r,y,q,d⟩ := (b _ l).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [m]) a.le) (S.positive_d _ l).le

def Eligible {α : Type} (L : α → Site R3) (τ a : ℝ) (k : ℕ) (I : Finset α) :=
  I.card = k+2 ∧ ∃ X, Exact L I X ∧
    BandAt L τ a I X (Metric.diam ((fun j => (L j).foot X) '' (I : Set α)))

theorem diameter {α : Type} {L : α → Site R3} {I : Finset α}
    (w : Mark L I X r d) : Metric.diam ((fun j => (L j).foot X) '' (I : Set α)) = d := by
  obtain ⟨x,hx,y,hy,t⟩ := w.attained
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (t ▸ dist_nonneg : 0 ≤ d) ?_
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact w.spread _ ha _ hb
  rw [← t]
  exact Metric.dist_le_diam_of_mem (I.finite_toSet.image _).isBounded
    ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩

theorem count (pt : 0 < τ) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ a : ℝ, 0 < a → ∀ A : Finset (Finset α), (∀ i ∈ A, Eligible L τ a k i) →
      (A.card:ℝ) ≤ C * (Count.support A).card * (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  obtain ⟨f,p,t⟩ := all_bands V P pt
  obtain ⟨j,v⟩ := ((Repetition.Small.const 256).mul p).bound
  refine ⟨_,j,Repetition.constant_pos (by decide : 0 < 1) 0 j,?_⟩
  intro α _ _ n L sk k pk cap a pa A h
  let Q := BandAt L τ a
  have choose (i) (m : i ∈ A) :
      i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,v⟩ := h _ m
    have e : Leads none L i X := u
    obtain ⟨r,z,w⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    refine ⟨l,X,r,z,w,?_⟩
    rwa [diameter w] at v
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap choose
  let S : Sample R3 := ⟨α,n,L,sk,k,pk,cap,U,s⟩
  have u := card_le_card (support_mono sub)
  have size := (t S ⟨a,pa,w⟩).trans (Nat.mul_le_mul_right _ u)
  have z : A.card ≤ 1 * (((Nat.log 2 (levels (Fintype.card α))+2)^j *
      (levels (Fintype.card α))^0) * (Count.support A).card) := by
    rw [one_mul,pow_zero,mul_one]
    apply le_trans _ (Nat.mul_le_mul_right _ (v _))
    exact many.trans ((Nat.mul_le_mul_left 256 size).trans_eq (by ring))
  simpa only [pow_zero,mul_one] using Repetition.convert_count n z

end
end Voronoi.Aspect
