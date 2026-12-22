import Voronoi.Local.Caps

/-!
# Keeping the prescribed contact positions through the role partition
-/

namespace Voronoi.Local

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {A₀ : Finset R3} {C₀ : Finset S.label → Finset R3} {r₀ : Finset S.label → ℕ}
variable {F₀ : Finset (Finset S.label)} {o : Finset S.label → Finset S.label}
open Stations

def Witness {α : Type} (L : α → Site R3) (q : Finset α → α → R3) (d h : Finset α → ℝ)
    (k : ℕ) (I : Finset α) :=
  I.card = k+2 ∧ ∃ X, Exact L I X ∧
    d I = Metric.diam ((fun j => (L j).foot X) '' (I : Set α)) ∧ Width L I X (h I) ∧
      (fun x => (L x).foot X) = q I

theorem count_marks (pk : 2 ≤ K) :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ (q : Finset α → α → R3) (d h : Finset α → ℝ), ∀ A : Finset (Finset α), (∀ i ∈ A, Witness L q d h k i) →
    Free K q d (fun i => d i^2/h i) A →
      (A.card:ℝ) ≤ C * (Count.support A).card * (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨f,p,t⟩ := bound pk
  obtain ⟨j,v⟩ := ((Repetition.Small.const 256).mul p).bound
  refine ⟨_,j,Repetition.constant_pos (by decide : 0 < 1) 0 j,?_⟩
  intro α _ _ n L sk k kk cap q d₀ h₀ A h law
  let Q := fun i X d => d₀ i = d ∧ Width L i X (h₀ i) ∧ (fun x => (L x).foot X) = q i
  have choose (i) (m : i ∈ A) :
      i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,v⟩ := h _ m
    have e : Leads none L i X := u
    obtain ⟨r,z,w⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    refine ⟨l,X,r,z,w,?_⟩
    rwa [Aspect.diameter w] at v
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap choose
  let S : Sample R3 := ⟨α,n,L,sk,k,kk,cap,U,s⟩
  have u := card_le_card (support_mono sub)
  have e : Applies K S := by
    refine ⟨d₀,h₀,fun i m => ⟨(w i m).1,(w i m).2.1⟩,?_⟩
    have same (i) (mi : i ∈ U) : S.Q i = q i := (w _ mi).2.2
    intro i mi j mj k mk f
    apply law _ (sub mi) _ (sub mj) _ (sub mk)
    refine ⟨f.left,f.later,f.middle,f.right,?_,?_,?_⟩
    · unfold Close
      rw [← same _ mi,← same _ mj]
      exact f.ij
    · unfold Close
      rw [← same _ mj,← same _ mk]
      exact f.jk
    · unfold Close
      rw [← same _ mi,← same _ mk]
      exact f.ik
  have size := (t S e).trans (Nat.mul_le_mul_right _ u)
  have z : A.card ≤ 1 * (((Nat.log 2 (levels (Fintype.card α))+2)^j *
      (levels (Fintype.card α))^0) * (Count.support A).card) := by
    rw [one_mul,pow_zero,mul_one]
    apply le_trans _ (Nat.mul_le_mul_right _ (v _))
    exact many.trans ((Nat.mul_le_mul_left 256 size).trans_eq (by ring))
  simpa only [pow_zero,mul_one] using Repetition.convert_count n z

end
end Voronoi.Local
