import Voronoi.Scales.Caps
import Voronoi.Aspect.Count

/-!
# From exact winners to marked configurations
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

def Follows (K τ : ℝ) (S : Sample R3) := ∃ a t, Law K a ∧ Marks S τ a t

theorem all_scales (V : Motion) (P : Angles) (a : 0 < τ) (K : ℝ) :
    Guard.Bound (χ:=none) (Follows K τ) := by
  let c := min (min 1 (P.atQ 0).δ) τ / 128000000
  have v := (P.atQ 0).pos
  have pc : 0 < c := by unfold c; positivity
  have b : 128000000*c ≤ min (min 1 (P.atQ 0).δ) τ := by unfold c; linarith
  obtain ⟨l,u⟩ := le_min_iff.mp b
  obtain ⟨e,g⟩ := le_min_iff.mp l
  obtain ⟨ε,η,J,p⟩ := Setup.make pc (by linarith only [pc,e])
  have hi := all_breadths V P (show 0 < τ*(c/64) by positivity)
  have lo := thin (directed V P p (by linarith only [pc,g]) u (max 2 K)) pc p.cap
  refine lo.split hi ?_
  rintro S ⟨f,t,law,m⟩
  let k := fun i => decide (64*f (t i) ≤ c)
  obtain ⟨f',w,r⟩ := on_finite law (S.M.image t) (by
    intro x h
    obtain ⟨j,l,rfl⟩ := mem_image.mp h
    exact m.pos _ l)
  have same (i) (mi : i ∈ S.M) := r _ (mem_image_of_mem t mi)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · left
    refine ⟨f',t,⟨fun _ h => m.pos _ (sub h),?_,?_⟩,w,?_⟩
    · intro j h
      rw [diam,same _ (sub h)]
      exact m.size _ (sub h)
    · intro j h
      rw [same _ (sub h)]
      exact m.band _ (sub h)
    intro j h
    rw [same _ (sub h)]
    exact of_decide_eq_true ((mem_fiber.mp h).2.trans z)
  right
  intro j h
  have m₀ : ¬64*f (t j) ≤ c := fun x => z ((mem_fiber.mp h).2.symm.trans (decide_eq_true x))
  obtain ⟨x,r,y,q,d⟩ := (m.band _ (sub h)).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [m₀]) a.le) (S.positive_d _ (sub h)).le

def Eligible {α : Type} (L : α → Site R3) (τ : ℝ) (a : ℝ → ℝ) (k : ℕ) (I : Finset α) :=
  I.card = k+2 ∧ ∃ X, Exact L I X ∧
    let d := Metric.diam ((fun j => (L j).foot X) '' (I : Set α))
    ∃ s > 0, d = diam a s ∧ Aspect.BandAt L τ (a s) I X d

theorem count (K : ℝ) (pt : 0 < τ) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ a : ℝ → ℝ, Law K a → ∀ A : Finset (Finset α), (∀ i ∈ A, Eligible L τ a k i) →
      (A.card:ℝ) ≤ C * (Count.support A).card * (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  obtain ⟨f,p,t⟩ := all_scales V P pt K
  obtain ⟨j,v⟩ := ((Repetition.Small.const 256).mul p).bound
  refine ⟨_,j,Repetition.constant_pos (by decide : 0 < 1) 0 j,?_⟩
  intro α _ _ n L sk k pk cap a pa A h
  let Q := fun i X d => ∃ s > 0, d = diam a s ∧ Aspect.BandAt L τ (a s) i X d
  have choose (i) (m : i ∈ A) :
      i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,v⟩ := h _ m
    have e : Leads none L i X := u
    obtain ⟨r,z,w⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    refine ⟨l,X,r,z,w,?_⟩
    rwa [Aspect.diameter w] at v
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap choose
  let S : Sample R3 := ⟨α,n,L,sk,k,pk,cap,U,s⟩
  have u := card_le_card (support_mono sub)
  choose! b positive size band using w
  have size := (t S ⟨a,b,pa,positive,size,band⟩).trans (Nat.mul_le_mul_right _ u)
  have z : A.card ≤ 1 * (((Nat.log 2 (levels (Fintype.card α))+2)^j *
      (levels (Fintype.card α))^0) * (Count.support A).card) := by
    rw [one_mul,pow_zero,mul_one]
    apply le_trans _ (Nat.mul_le_mul_right _ (v _))
    exact many.trans ((Nat.mul_le_mul_left 256 size).trans_eq (by ring))
  simpa only [pow_zero,mul_one] using Repetition.convert_count n z

end
end Voronoi.Scales
