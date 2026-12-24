import Voronoi.Powers.Range

/-!
# Uniform counting after separating the short pairs
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}

theorem blend_at (j₀ : ℕ) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ m, Guard.Pays (χ:=χ) (Mixed m) (fun l => (m+1)*f l) := by
  obtain ⟨f,s,y⟩ := uniform_at j₀
  refine ⟨_,(Agreement.Bound.const (2^(4*4))).mul s,?_⟩
  intro m S h
  have v : Guard.Pays (χ:=χ) (Law m) (fun l => (m+1)*f l) :=
    fun T t => y T _ ⟨m,rfl,t⟩
  exact (v.layers (fun _ => 2^(4*4)) (fun _ => parts) S h).trans_eq (by ring)

theorem blend :
    ∃ f, Repetition.Small f ∧ ∀ m, Guard.Pays (χ:=χ) (Mixed m) (fun l => (m+1)*f l) := by
  obtain ⟨f,s,y⟩ := blend_at (χ:=χ) 1
  exact ⟨f,s.small,y⟩

theorem either_at (j₀ : ℕ) :
    ∃ f, Agreement.Bound j₀ f ∧ ∀ m,
      Guard.Pays (χ:=χ) (fun S => Mixed m S ∨ Soft.Eligible 4 S) (fun l => (m+1)*f l) := by
  obtain ⟨f,s,y⟩ := blend_at j₀
  obtain ⟨g,t,z⟩ := Soft.count_at j₀ (by norm_num : (1:ℝ) ≤ 4)
  refine ⟨_,s.add t,?_⟩
  intro m S h
  have alt : Guard.Pays (χ:=χ) (Soft.Eligible 4) (fun l => (m+1)*g l) :=
    fun T a => (z T a).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)))
  exact ((y m).either alt S h).trans_eq (by ring)

theorem either :
    ∃ f, Repetition.Small f ∧ ∀ m,
      Guard.Pays (χ:=χ) (fun S => Mixed m S ∨ Soft.Eligible 4 S) (fun l => (m+1)*f l) := by
  obtain ⟨f,s,y⟩ := either_at (χ:=χ) 1
  exact ⟨f,s.small,y⟩

end
end Voronoi.Powers
