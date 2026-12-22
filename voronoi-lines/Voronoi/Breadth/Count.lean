import Voronoi.Breadth.Caps
import Voronoi.Short.Marks

/-!
# The count of exact triples and quartets with one distant contact
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {tag : Keys S n} {val : Value S} {z z' : S.label}
open Bundle
variable {m l₀' : ℕ}

theorem all_breadths (V : Motion χ) (P : Angles χ) (a : 0 < τ) :
    Guard.Bound (χ:=χ) (fun S => Spread S τ) := by
  let c := min (min 1 (P.atQ 0).δ) (min τ (τ^2)) / 1000
  have v := (P.atQ 0).pos
  have pc : 0 < c := by unfold c; positivity
  have b : 1000*c ≤ min (min 1 (P.atQ 0).δ) (min τ (τ^2)) := by unfold c; linarith
  obtain ⟨l,u⟩ := le_min_iff.mp b
  obtain ⟨e,g⟩ := le_min_iff.mp l
  obtain ⟨t,d⟩ := le_min_iff.mp u
  obtain ⟨ε,η,J,p⟩ := Setup.make pc e
  have low := cap V P a p (by linarith only [pc,g]) d (by linarith only [pc,t])
  let κ := c/4
  have k : 0 < κ := by unfold κ; positivity
  refine low.split (Guard.turning V P (by positivity : 0 < 4/(κ^2/2))) ?_
  intro S f
  let y := fun i : Finset S.label =>
    decide (∀ x ∈ i, ∀ z ∈ i, gap (S.L x).u (S.L z).u ≤ κ)
  refine ⟨y,?_⟩
  intro i _
  by_cases e : y i = true
  · exact .inl ⟨fun _ m => f _ (mem_fiber.mp m).1,
      fun _ m => of_decide_eq_true ((mem_fiber.mp m).2.trans e)⟩
  right
  intro j w
  have l : ¬∀ x ∈ j, ∀ z ∈ j, gap (S.L x).u (S.L z).u ≤ κ :=
    fun r => e ((mem_fiber.mp w).2.symm.trans (decide_eq_true r))
  push Not at l
  obtain ⟨x,g,z,l,r⟩ := l
  have s := pow_le_pow_left₀ k.le r.le 2
  rw [gap_sq (S.L x).unit (S.L z).unit] at s
  have w : |inner ℝ (S.L x).u (S.L z).u| ≤ 1-κ^2/2 := by linarith only [s]
  exact ⟨x,g,z,l,Transverse.across (by positivity) (S.L x).unit (S.L z).unit w⟩

def Eligible {α : Type} (L : α → Site R3) (τ : ℝ) (k : ℕ) (I : Finset α) :=
  I.card = k+2 ∧ ∃ X, Exact L I X ∧ ∃ x ∈ I, ∃ y ∈ I,
    ∀ a ∈ I, ∀ b ∈ I, τ*dist ((L a).foot X) ((L b).foot X) ≤ ‖(L x).residual ((L y).foot X)‖

theorem count (pt : 0 < τ) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ A : Finset (Finset α), (∀ i ∈ A, Eligible L τ k i) →
      (A.card:ℝ) ≤ C * (Count.support A).card * (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  obtain ⟨f,p,t⟩ := all_breadths V P pt
  obtain ⟨j,v⟩ := ((Repetition.Small.const 256).mul p).bound
  refine ⟨_,j,Repetition.constant_pos (by decide : 0 < 1) 0 j,?_⟩
  intro α _ _ n L sk k pk cap A h
  let Q := BroadAt L τ
  have choose (i) (m : i ∈ A) :
      i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,a,m,b,t,v⟩ := h _ m
    have e : Leads none L i X := u
    obtain ⟨r,z,w⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    obtain ⟨x,hx,y,hy,d⟩ := w.attained
    refine ⟨l,X,r,z,w,a,m,b,t,?_⟩
    rw [← d]
    exact v x hx y hy
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap choose
  let S : Sample R3 := ⟨α,n,L,sk,k,pk,cap,U,s⟩
  have u := card_le_card (support_mono sub)
  have size := (t S w).trans (Nat.mul_le_mul_right _ u)
  have z : A.card ≤ 1 * (((Nat.log 2 (levels (Fintype.card α))+2)^j *
      (levels (Fintype.card α))^0) * (Count.support A).card) := by
    rw [one_mul,pow_zero,mul_one]
    apply le_trans _ (Nat.mul_le_mul_right _ (v _))
    exact many.trans ((Nat.mul_le_mul_left 256 size).trans_eq (by ring))
  simpa only [pow_zero,mul_one] using Repetition.convert_count n z

end
end Voronoi.Breadth
