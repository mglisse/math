import Voronoi.Exposure.Standard
import Voronoi.Chords.Caps

/-!
# Counting exact triples and quartets with separated projections
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

theorem all_chords_at {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (a : 0 < τ) :
    Guard.Bound (χ:=χ) (ChordsAt τ) (Agreement.Bound j₀) := by
  let c := min τ 1 / 5
  have p : 0 < c := by unfold c; positivity
  have m : c ≤ 1/4 := by unfold c; linarith only [min_le_right τ (1:ℝ)]
  have t : 5*c ≤ τ := by unfold c; linarith only [min_le_left τ (1:ℝ)]
  obtain ⟨B,A,K,R,⟨d⟩⟩ := parameters P p m
  have b := d.room.pb
  have h := (P.atQ 0).pos
  let κ := min (c/(80*B)) ((P.atQ 0).δ*(c/2)/1608)
  have k : 0 < κ := by unfold κ; positivity
  have u : 20*B*(4*κ) ≤ c := by
    have e : κ ≤ c/(80*B) := min_le_left _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 80*B)).mp e]
  have v : 402*(4*κ) ≤ (P.atQ 0).δ*(c/2) := by
    have e : κ ≤ (P.atQ 0).δ*(c/2)/1608 := min_le_right _ _
    linarith only [e]
  refine (caps d V pv pz t k u v).split (Guard.turning_at V P pv pz (by positivity : 0 < 4/(κ^2/2))) ?_
  intro S f
  let y := fun i : Finset S.label =>
    decide (∀ x ∈ i, ∀ z ∈ i, gap (S.L x).u (S.L z).u ≤ κ)
  refine ⟨y,?_⟩
  intro i _
  by_cases e : y i = true
  · exact .inl ⟨fun _ _ _ l => f ⟨(mem_fiber.mp l.mem).1,l.left,l.right,l.ne⟩,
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
  exact ⟨x,g,z,l,across (by positivity) (S.L x).unit (S.L z).unit w⟩

theorem all_chords (V : Motion χ) (P : Angles χ) (a : 0 < τ) :
    Guard.Bound (χ:=χ) (ChordsAt τ) := 
  (all_chords_at V P (V.slow _).iterated P.slow.iterated a).classical_rate

def Eligible {α : Type} (L : α → Site R3) (τ : ℝ) (k : ℕ) (I : Finset α) :=
  I.card = k+2 ∧ ∃ X, Exact L I X ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    ∀ a ∈ I, ∀ b ∈ I, τ*dist ((L a).foot X) ((L b).foot X) ≤ dist ((L x).foot X) ((L y).foot X)

theorem count (pt : 0 < τ) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ A : Finset (Finset α), (∀ i ∈ A, Eligible L τ k i) →
      (A.card:ℝ) ≤ C * (Count.support A).card * (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  obtain ⟨f,p,t⟩ := all_chords V P pt
  obtain ⟨j,v⟩ := ((Repetition.Small.const 256).mul p).bound
  refine ⟨_,j,Repetition.constant_pos (by decide : 0 < 1) 0 j,?_⟩
  intro α _ _ n L sk k pk cap A h
  let Q := fun i : Finset α => fun X d =>
    ∀ x ∈ i, ∀ y ∈ i, x ≠ y → τ*d ≤ dist ((L x).foot X) ((L y).foot X)
  have choose (i) (m : i ∈ A) :
      i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,b⟩ := h _ m
    have e : Leads none L i X := u
    obtain ⟨r,z,w⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    obtain ⟨x,hx,y,hy,d⟩ := w.attained
    refine ⟨l,X,r,z,w,?_⟩
    rw [← d]
    exact fun _ a _ s m => b _ a _ s m x hx y hy
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap choose
  let S : Sample R3 := ⟨α,n,L,sk,k,pk,cap,U,s⟩
  have u := card_le_card (support_mono sub)
  have size := (t S (fun _ _ _ e => w _ e.mem _ e.left _ e.right e.ne)).trans
    (Nat.mul_le_mul_right _ u)
  have z : A.card ≤ 1 * (((Nat.log 2 (levels (Fintype.card α))+2)^j *
      (levels (Fintype.card α))^0) * (Count.support A).card) := by
    rw [one_mul,pow_zero,mul_one]
    apply le_trans _ (Nat.mul_le_mul_right _ (v _))
    exact many.trans ((Nat.mul_le_mul_left 256 size).trans_eq (by ring))
  simpa only [pow_zero,mul_one] using Repetition.convert_count n z

end
end Voronoi.Chords
