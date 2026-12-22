import Voronoi.Precision.Parallel

/-!
# Using either a separated direction or a broad chord
-/

namespace Voronoi.Precision

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {ι : Type} {L₁ : ι → Site R3} {M₀ : Finset (Finset ι)}
variable {r₀ : Finset ι → ℕ} {u₀ : ι × ι → ℕ}
open Arbitrary Filter
open scoped Topology
variable {B₀ : ι → Site R3} {j₀ : Type} {v₀ : j₀ ↪ ι}

theorem good (g : Protected S.L q R) (mi : i ∈ S.M) (h : ‖S.X i‖ ≤ R) :
    Allowed S.L (fun _ => q) i ∨ Broad S i := by
  obtain ⟨x,y,b,d⟩ := Bundle.achieved mi
  rw [dist_eq_norm] at d
  rcases g y x b.ne.symm with r|r
  · exact .inr ⟨y,b.right,x,b.left,d.ge.trans (r _ h).le⟩
  exact .inl (fun _ _ => ⟨y,b.right,x,b.left,r⟩)

theorem restricted :
    ∃ f : ℕ → ℕ, Repetition.Small f ∧
    ∀ (S : Sample R3 χ) (q : ℕ) (R : ℝ), Protected S.L q R →
      (∀ i ∈ S.M, ‖S.X i‖ ≤ R) → S.M.card ≤ (q+3)*f (levels S.n)*S.n^2 := by
  obtain ⟨f,p,c⟩ := charged_or (χ:=χ)
  refine ⟨f,p,?_⟩
  intro S q R h w
  have b := c S (fun _ => q) (fun i m => good (S:=S) h m (w i m))
  rw [sum_const,smul_eq_mul] at b
  have v : (Count.support S.M).card ≤ S.n^2 :=
    (support_bound (M:=S.M) (fun i _ => subset_univ i)).trans_eq (by rw [card_univ])
  exact b.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ v)).trans_eq (by ring))

def Held (L : ι → Site R3) (k : ℕ) (R : ℝ) (i : Finset ι) :=
  i.card = k+2 ∧ ∃ x, ‖x‖ ≤ R ∧ Exact L i x

theorem sets :
    ∃ f : ℕ → ℕ, Repetition.Small f ∧
    ∀ {ι : Type} [Fintype ι], 1 ≤ Fintype.card ι →
    ∀ (L : ι → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ q R, Protected L q R → ∀ M : Finset (Finset ι), (∀ i ∈ M, Held L k R i) →
      M.card ≤ (q+3)*f (levels (Fintype.card ι))*(Fintype.card ι)^2 := by
  obtain ⟨f,p,c⟩ := restricted (χ:=none)
  refine ⟨_,(Repetition.Small.const 256).mul p,?_⟩
  intro ι _ n L sk k pk cap q R h M t
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let Q := fun (_ : Finset ι) (X : R3) (_ : ℝ) => ‖X‖ ≤ R
  have choose (i) (m : i ∈ M) : i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d := by
    obtain ⟨l,X,u,v⟩ := t _ m
    have e : Leads none L i X := v
    obtain ⟨r,z,w⟩ := e.mark (fun _ _ _ _ ne => sk.feet ne X) (by omega)
    exact ⟨l,X,r,z,w,u⟩
  obtain ⟨U,_,many,s,w⟩ := color_marks sk cap choose
  let S : Sample R3 := ⟨ι,n,L,sk,k,pk,cap,U,s⟩
  have b := c S q R h w
  refine many.trans (Nat.mul_le_mul_left 256 b |>.trans_eq ?_)
  change 256 * ((q+3)*f (levels S.n)*S.n^2) = (q+3)*(256*f (levels S.n))*S.n^2
  ring

end
end Voronoi.Precision
