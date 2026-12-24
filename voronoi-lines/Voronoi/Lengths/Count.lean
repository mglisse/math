import Voronoi.Exposure.Standard
import Voronoi.Lengths.Price

/-!
# The pair bound under the length condition
-/

namespace Voronoi.Lengths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Powers
variable {f : Frame R3} {o o' o₁ o₂ : Bool} {π : ℕ → ℕ}

theorem framed_at {j₀ : ℕ} (V : Motion χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P.labels) (p : Rising.Units P c ε η J 1) (tiny : ceiling 6*c ≤ 1) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ n : ℕ,
      Guard.Pays (χ:=χ) (Flight.Framed (Rule n) c J) (fun l => Lengths.fee n*f l) := by
  obtain ⟨f,s,y⟩ := Lengths.bound_at V pv pz p
  obtain ⟨g,b,z⟩ := Soft.count_at j₀ (by norm_num [threshold] : (1:ℝ) ≤ threshold)
  obtain ⟨u,d,v⟩ := Powers.few_at j₀
  have t := (Agreement.Bound.const 16).mul d
  refine ⟨_,(Agreement.Bound.const 4).mul (b.add (t.add s)),?_⟩
  intro n S h
  have w : Guard.Pays (χ:=χ) (Reduced (2*sufficient n+100)) (fun l => Lengths.fee n*(16*u l)) := by
    intro T e
    have a₀ := v T (Tilted.fee (sufficient n)) ⟨_,rfl,e⟩
    refine a₀.trans (Nat.mul_le_mul_left _ ?_)
    dsimp only
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (first _)
  have a₀ : Guard.Pays (χ:=χ) (Soft.Eligible threshold) (fun l => Lengths.fee n*g l) :=
    fun T e => (z T e).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (fee_pos n)))
  have v₀ : Guard.Pays (χ:=χ) (Flight.Framed (Rule n) c J)
      (fun l => 4*(Lengths.fee n*g l+(Lengths.fee n*(16*u l)+Lengths.fee n*f l))) :=
    (a₀.either (w.either (y n))).layers (fun _ => 4) (fun _ h => partition h p.narrow tiny)
  exact (v₀ S h).trans_eq (by ring)

theorem framed (V : Motion χ) (p : Rising.Units P c ε η J 1) (tiny : ceiling 6*c ≤ 1) :
    ∃ f, Repetition.Small f ∧ ∀ n : ℕ,
      Guard.Pays (χ:=χ) (Flight.Framed (Rule n) c J) (fun l => Lengths.fee n*f l) := by
  obtain ⟨f,s,y⟩ := framed_at V (fun b => (V.slow b).iterated) P.slow.iterated p tiny
  exact ⟨f,s.small,y⟩

def Cost (p : ℕ) (S : Sample R3 χ) := ∃ n, p = Lengths.fee n ∧ Rule n S

theorem count_at (j₀ : ℕ) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ (S : Sample R3 χ) p, Cost p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨V,pv⟩ := Interleave.motion χ j₀
  obtain ⟨P,pz⟩ := Interleave.angles χ
  obtain ⟨c,ε,η,J,d,q⟩ := Lengths.units P
  obtain ⟨f,s,y⟩ := framed_at V pv (pz _) d q
  obtain ⟨B,u,b,r⟩ := Flight.reduce_cost_at V P (pv _) (pz _) d.toSetup
  refine ⟨_,(Agreement.Bound.const 2).mul (((Agreement.Bound.const B).mul s).add b),?_⟩
  rintro S _ ⟨n,rfl,h⟩
  have z := r (Lengths.stable n) (y n) S h
  refine z.trans (Nat.mul_le_mul_left _ ?_)
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left (u (levels S.n)) (fee_pos n)) _)).trans_eq (by ring)

theorem count :
    ∃ f, Repetition.Small f ∧ ∀ (S : Sample R3 χ) p, Cost p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := count_at (χ:=χ) 1
  exact ⟨f,s.small,y⟩

end
end Voronoi.Lengths
