import Voronoi.Guard.Classes
import Voronoi.Nearby

/-!
# The transverse bound, with no separation hypothesis on the feet
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)} {T : ℝ}

theorem narrow_count {j₀ : ℕ} (p : Tuning P A H B K c M γ ρ) (V : Motion χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) :
    Bound (χ:=χ) (fun S => Turning A S ∧ ∀ i ∈ S.M, H*S.d i < S.r i) (Agreement.Bound j₀) := by
  obtain ⟨m,f,l⟩ := Exponent.mesh R3 1 (by norm_num : (0:ℝ) < 1/8)
  refine (both p V pv pz).partition m ?_
  rintro S ⟨a,t⟩
  have high : 4000 ≤ H := by
    have big := p.high
    unfold spanC at big
    linarith only [big,p.one]
  obtain ⟨r,h⟩ := S.choose_role 0
  let c := fun j => f (ContactOrder.normal S j (r j))
  refine ⟨Fin m,c,(card_le_univ _).trans (by simp),?_⟩
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine patch (a.sub sub) high (fun _ m => t _ (sub m)) r (fun _ m => (h _ (sub m)).1) ?_
  intro j u k v
  exact (l _ _ (ContactOrder.norm_normal (sub u) (h _ (sub u)).1).le
    (ContactOrder.norm_normal (sub v) (h _ (sub v)).1).le
    ((mem_fiber.mp u).2.trans (mem_fiber.mp v).2.symm)).le

theorem turning_at {j₀ : ℕ} (V : Motion χ) (P : Angles χ)
    (pv : Agreement.Bound j₀ (V.price V.need)) (pz : Agreement.Bound j₀ P.labels) (a : 0 < A) : Bound (χ:=χ) (Turning A) (Agreement.Bound j₀) := by
  obtain ⟨H,B,K,c,M,γ,ρ,p,_⟩ := tune V P a
  refine (Bound.from_feasible (wide_count_cost V P pv pz H)).split (narrow_count p V pv pz) ?_
  intro S w
  let f := fun i => decide (S.r i ≤ H*S.d i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl (fun _ m => of_decide_eq_true ((eq _ m).trans z))
  exact .inr ⟨w.sub sub,fun _ m => lt_of_not_ge (fun e => z
    ((eq _ m).symm.trans (decide_eq_true e)))⟩

theorem turning (V : Motion χ) (P : Angles χ) (a : 0 < A) : Bound (χ:=χ) (Turning A) := 
  (turning_at V P (V.slow _).iterated P.slow.iterated a).classical_rate

theorem one_pair (pt : 0 < τ) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ A : Finset (Finset α), Family L A k →
      (∀ i ∈ A, ∃ x ∈ i, ∃ y ∈ i, |inner ℝ (L x).u (L y).u| ≤ 1-τ) →
      (A.card:ℝ) ≤ C * (Count.support A).card * (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  obtain ⟨f,p,t⟩ := turning V P (by positivity : 0 < 4/τ)
  obtain ⟨j,v⟩ := ((Repetition.Small.const 256).mul p).bound
  refine ⟨_,j,Repetition.constant_pos (by decide : 0 < 1) 0 j,?_⟩
  intro α _ _ n L sk k pk cap A g h
  obtain ⟨U,sub,many,⟨s⟩⟩ := g.retain sk cap
  let S : Sample R3 := ⟨α,n,L,sk,k,pk,cap,U,s⟩
  have w : Turning (4/τ) S := by
    intro i hi
    obtain ⟨x,hx,y,hy,sep⟩ := h i (sub hi)
    exact ⟨x,hx,y,hy,across pt (L x).unit (L y).unit sep⟩
  have u := card_le_card (support_mono sub)
  have size := (t S w).trans (Nat.mul_le_mul_right _ u)
  have z : A.card ≤ 1 * (((Nat.log 2 (levels (Fintype.card α))+2)^j *
      (levels (Fintype.card α))^0) * (Count.support A).card) := by
    rw [one_mul,pow_zero,mul_one]
    apply le_trans _ (Nat.mul_le_mul_right _ (v _))
    exact many.trans ((Nat.mul_le_mul_left 256 size).trans_eq (by ring))
  simpa only [pow_zero,mul_one] using Repetition.convert_count n z

end
end Voronoi.Guard
