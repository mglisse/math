import Voronoi.Flight.Count

/-!
# A transfer for geometric hypotheses on the prescribed witnesses
-/

namespace Voronoi.Flight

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
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Travel
variable {H₀ h ℓ α β γ : ℝ}

/-- The extra sample condition must follow from the specified centers on any subfamily,
for any representation of the winning lines and coloring by their roles. -/
def Preserved (G : Sample R3 → Prop) {B : Finset (AffineSubspace ℝ R3)}
    (M : Finset (Finset ↥B)) (X : Finset ↥B → R3) :=
  ∀ [LinearOrder ↥B] (n : 1 ≤ Fintype.card ↥B) (A : ↥B → Site R3),
  (∀ i : B, Set.range (A i).atStation = (i.val : Set R3)) →
  ∀ (sk : Skew A) (k) (pk : 1 ≤ k) (cap : k ≤ 2) (U : Finset (Finset ↥B)), U ⊆ M →
  ∀ (s : Colored A U k), (∀ i ∈ U, s.center i = X i) → G ⟨↥B,n,A,sk,k,pk,cap,U,s⟩

/-- A parameter may multiply the pair budget. All other constants
are independent of this parameter. -/
theorem transfer_factor {G : ℕ → Sample R3 → Prop}
    (cost : ∃ f, Repetition.Small f ∧ ∀ S m, G m S →
      S.M.card ≤ (Count.support S.M).card * (m*f (levels S.n))) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ R3)).Pairwise
      (fun i j => Disjoint (i : Set R3) (j : Set R3) ∧ ¬i.Parallel j) →
    ∀ M : Finset (Finset ↥L), ∀ X : Finset ↥L → R3,
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L (X I)) →
    ∀ m : ℕ, Preserved (G m) M X →
    (M.card : ℝ) ≤ C * (m * (M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨f,p,t⟩ := cost
  obtain ⟨j,v⟩ := ((Repetition.Small.const 256).mul p).bound
  have pos := Repetition.constant_pos (by decide : 0 < 1) 0 j
  generalize e : Repetition.constant 1 0 j = C at pos
  refine ⟨2*C,j,by positivity,?_⟩
  intro L ne dim skew M X exacts m keep
  choose A h using fun i : L => Lines.realization (dim i i.property)
  have sk := ContactOrder.skew h skew
  letI : LinearOrder ↥L := LinearOrder.lift' (Fintype.equivFin ↥L) (Fintype.equivFin ↥L).injective
  have n : 1 ≤ Fintype.card ↥L := by rw [Fintype.card_coe]; exact card_pos.mpr ne
  have pair : (Count.support M).card ≤ (M.biUnion fun I => I.powersetCard 2).card :=
    (ContactOrder.supported_le M).trans (card_le_card (by
      intro e a
      simp only [mem_biUnion] at a ⊢
      exact a))
  rw [mul_assoc (2:ℝ) C,mul_assoc (2:ℝ)]
  apply ContactOrder.mix (p:=fun k I => I.card = k+2) (fun i l => (exacts i l).1)
    (fun _ _ _ a => a)
  intro k pk cap B sub ht
  have choose (i) (m : i ∈ B) :
      i.card = k+2 ∧ ∃ Y r d, Mark A i Y r d ∧ Y = X i := by
    have l := ht i m
    have b : Exact A i (X i) := fun x => ((exacts i (sub m)).2 x).trans
      ((Lines.nearest_iff h x).trans (Nearest.exact_winners A (X i) x))
    have z : Leads none A i (X i) := b
    obtain ⟨r,d,w⟩ := z.mark (fun _ _ _ _ ne => sk.feet ne _) (by omega)
    exact ⟨l,X i,r,d,w,rfl⟩
  obtain ⟨U,u,many,s,w⟩ := color_marks (Q:=fun i Y _ => Y = X i) sk cap choose
  let S : Sample R3 := ⟨↥L,n,A,sk,k,pk,cap,U,s⟩
  have g : G m S := keep n A h sk k pk cap U (u.trans sub) s w
  have size := (t S m g).trans (Nat.mul_le_mul_right _
    ((card_le_card (support_mono (u.trans sub))).trans pair))
  have z : B.card ≤ 1 * (((Nat.log 2 (levels (Fintype.card ↥L))+2)^j *
      (levels (Fintype.card ↥L))^0) * (m*(M.biUnion fun I => I.powersetCard 2).card)) := by
    rw [one_mul,pow_zero,mul_one]
    apply le_trans _ (Nat.mul_le_mul_right _ (v _))
    exact many.trans ((Nat.mul_le_mul_left 256 size).trans_eq (by ring))
  simpa only [e,pow_zero,mul_one,Fintype.card_coe,Nat.cast_mul] using Repetition.convert_count n z

theorem transfer {G : Sample R3 → Prop} (cost : Guard.Bound G) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ R3)).Pairwise
      (fun i j => Disjoint (i : Set R3) (j : Set R3) ∧ ¬i.Parallel j) →
    ∀ M : Finset (Finset ↥L), ∀ X : Finset ↥L → R3,
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L (X I)) →
    Preserved G M X →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨f,p,t⟩ := cost
  have b : ∃ f, Repetition.Small f ∧ ∀ (S : Sample R3) (m : ℕ), (m = 1 ∧ G S) →
      S.M.card ≤ (Count.support S.M).card * (m*f (levels S.n)) := by
    refine ⟨f,p,?_⟩
    rintro S _ ⟨rfl,h⟩
    rw [one_mul]
    exact t S h
  obtain ⟨C,j,h,u⟩ := transfer_factor (G:=fun m S => m = 1 ∧ G S) b
  refine ⟨C,j,h,?_⟩
  intro L ne dim skew M X exacts keep
  have z : Preserved (fun S => 1 = (1:ℕ) ∧ G S) M X := by
    intro _ n A a sk k pk cap U s v g
    exact ⟨rfl,keep n A a sk k pk cap U s v g⟩
  simpa only [one_mul,Nat.cast_one] using u L ne dim skew M X exacts 1 z

end
end Voronoi.Flight
