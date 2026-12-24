import Voronoi.Exposure.Standard
import Voronoi.Tilted.Partition

/-!
# Uniform cost for a width or direction condition
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}

def fee (n : ℕ) := Nat.log 2 (2*n+105)+4

theorem fee_pos (n : ℕ) : 0 < fee n := by unfold fee; omega

theorem comparison (n : ℕ) : budget (Nat.log 2 n+2)+1 ≤ fee n*2000 := by
  have v := Nat.log_mono_right (b:=2) (by omega : n ≤ 2*n+105)
  unfold budget fee
  omega

theorem last_at {j₀ : ℕ} (V : Motion χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ n : ℕ, 1 ≤ n → Guard.Pays (χ:=χ) (Last n c J) (fun l => fee n*f l) := by
  obtain ⟨f,s,y⟩ := Powers.by_cover_at V pv pz p
  refine ⟨_,(Agreement.Bound.const 2000).mul s,?_⟩
  rintro n k S ⟨h,a,t,g⟩
  have v := h.cover k g (by linarith only [p.narrow])
  refine (y S a t _ g v).trans (Nat.mul_le_mul_left _ ?_)
  dsimp only
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (comparison _)

theorem last (V : Motion χ) (p : Rising.Units P c ε η J 1) :
    ∃ f, Repetition.Small f ∧ ∀ n : ℕ, 1 ≤ n → Guard.Pays (χ:=χ) (Last n c J) (fun l => fee n*f l) := by
  obtain ⟨f,s,y⟩ := last_at V (fun b => (V.slow b).iterated) P.slow.iterated p
  exact ⟨f,s.small,y⟩

theorem framed_at {j₀ : ℕ} (V : Motion χ)
    (pv : ∀ b, Agreement.Bound j₀ (V.price b)) (pz : Agreement.Bound j₀ P.labels) (p : Rising.Units P c ε η J 1) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ n : ℕ, 1 ≤ n →
      Guard.Pays (χ:=χ) (Flight.Framed (Rule n) c J) (fun l => fee n*f l) := by
  obtain ⟨f,s,y⟩ := last_at V pv pz p
  obtain ⟨g,b,z⟩ := Soft.count_at j₀ (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨u,d,v⟩ := Powers.few_at j₀
  refine ⟨_,(Agreement.Bound.const 4).mul (b.add (d.add s)),?_⟩
  intro n k S h
  have w : Guard.Pays (χ:=χ) (Reduced (2*n+100)) (fun l => fee n*u l) :=
    fun T e => v T (fee n) ⟨2*n+100,rfl,e⟩
  have a₀ : Guard.Pays (χ:=χ) (Soft.Eligible 4) (fun l => fee n*g l) :=
    fun T e => (z T e).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (fee_pos n)))
  have bound : Guard.Pays (χ:=χ) (Flight.Framed (Rule n) c J)
      (fun l => 4*(fee n*g l+(fee n*u l+fee n*f l))) :=
    (a₀.either (w.either (y n k))).layers (fun _ => 4) (fun _ => partition)
  exact (bound S h).trans_eq (by ring)

theorem framed (V : Motion χ) (p : Rising.Units P c ε η J 1) :
    ∃ f, Repetition.Small f ∧ ∀ n : ℕ, 1 ≤ n →
      Guard.Pays (χ:=χ) (Flight.Framed (Rule n) c J) (fun l => fee n*f l) := by
  obtain ⟨f,s,y⟩ := framed_at V (fun b => (V.slow b).iterated) P.slow.iterated p
  exact ⟨f,s.small,y⟩

def Cost (p : ℕ) (S : Sample R3 χ) := ∃ n, 1 ≤ n ∧ p = fee n ∧ Rule n S

theorem count_at (j₀ : ℕ) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ (S : Sample R3 χ) p, Cost p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨V,pv⟩ := Interleave.motion χ j₀
  obtain ⟨P,pz⟩ := Interleave.angles χ
  obtain ⟨c,ε,η,J,d⟩ := Rising.units P (le_refl 1)
  obtain ⟨f,s,y⟩ := framed_at V pv (pz _) d
  obtain ⟨B,u,b,r⟩ := Flight.reduce_cost_at V P (pv _) (pz _) d.toSetup
  refine ⟨_,(Agreement.Bound.const 2).mul (((Agreement.Bound.const B).mul s).add b),?_⟩
  rintro S _ ⟨n,k,rfl,h⟩
  have z := r (Tilted.stable n) (y n k) S h
  refine z.trans (Nat.mul_le_mul_left _ ?_)
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left (u (levels S.n)) (fee_pos n)) _)).trans_eq (by ring)

theorem count :
    ∃ f, Repetition.Small f ∧ ∀ (S : Sample R3 χ) p, Cost p S →
      S.M.card ≤ (support S.M).card * (p*f (levels S.n)) := by
  obtain ⟨f,s,y⟩ := count_at (χ:=χ) 1
  exact ⟨f,s.small,y⟩

end
end Voronoi.Tilted
