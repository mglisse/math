import Voronoi.Windows.Pass

/-!
# Extreme diameters and an unchanged transverse allowance
-/

namespace Voronoi.Windows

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
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

variable {root : Finset S.label → Finset S.label}
open Paths

variable {h W₀ : Finset S.label → ℝ} {x' y' : S.label}
variable {F₀ : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ}

variable {y₀ y₁ : Finset S.label → Finset S.label}
open Plateaus (Step Cross Axes)
structure Choice (S : Sample R3 χ) (h : Finset S.label → ℝ)
    (r : Finset S.label → Finset S.label) : Prop where
  mem : ∀ i ∈ S.M, r i ∈ S.M
  band : ∀ i ∈ S.M, h (r i) = h i
  same : ∀ i ∈ S.M, ∀ j ∈ S.M, h i = h j → r i = r j

theorem extreme (S : Sample R3 χ) (h f : Finset S.label → ℝ) :
    ∃ r, Choice S h r ∧ ∀ i ∈ S.M, f i ≤ f (r i) := by
  let I := fun H => S.M.filter fun i => h i = H
  choose! r m v using fun H (b : (I H).Nonempty) => exists_max_image _ f b
  have ne (i) (mi : i ∈ S.M) : (I (h i)).Nonempty := ⟨i,mem_filter.mpr ⟨mi,rfl⟩⟩
  exact ⟨r ∘ h,⟨fun _ a => (mem_filter.mp (m _ (ne _ a))).1,
    fun _ a => (mem_filter.mp (m _ (ne _ a))).2,fun _ _ _ _ e => congrArg r e⟩,
    fun _ a => v _ (ne _ a) _ (mem_filter.mpr ⟨a,rfl⟩)⟩

theorem smallest (S : Sample R3 χ) (h : Finset S.label → ℝ) :
    ∃ r, Choice S h r ∧ ∀ i ∈ S.M, S.d (r i) ≤ S.d i := by
  obtain ⟨r,b,u⟩ := extreme S h (fun i => -S.d i)
  exact ⟨r,b,fun _ a => neg_le_neg_iff.mp (u _ a)⟩

theorem Data.order (p : Data S c ε η J δ a t h)
    (f : Choice S h y₀) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (e : 2*S.d (y₀ i) ≤ S.d (y₀ j)) : h i < h j := by
  have b := S.positive_d _ (f.mem _ mi)
  have g := p.mono (f.mem _ mi) (f.mem _ mj) (by linarith only [e,b])
  rw [f.band _ mi,f.band _ mj] at g
  refine g.lt_of_ne (fun eq => ?_)
  rw [← f.same _ mi _ mj eq] at e
  linarith only [b,e]

theorem smaller {V : R3} (v : Answer S c ε J b T D i x V)
    (pe : 0 < ε) (pd : 0 < d) (le : d ≤ D) :
    Answer S c ε J (b*D/d) T d i x V := by
  intro j mj y hy u hu l
  apply v _ mj _ hy _ hu
  refine ⟨l.near.trans (mul_le_mul_of_nonneg_left le (by positivity)),?_⟩
  intro Z M pm bound
  refine (l.test _ _ pm bound).trans ?_
  have eq : ε/100*d*(M+b*D/d*‖Z‖) = ε/100*d*M + ε/100*D*b*‖Z‖ := by
    field_simp
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le pe.le) pm]

end
end Voronoi.Windows
