import Voronoi.Scales.Pinned
import Voronoi.Scales.Trials

/-!
# Applying the angular test to the assigned scales
-/

namespace Voronoi.Scales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {a : ℝ → ℝ} {t : Finset S.label → ℝ} {A₀ : Finset R3} {g : Frame K A₀}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}

structure Ready (S : Sample R3 χ) (a : ℝ → ℝ) (t w : Finset S.label → ℝ) (ε η s : ℝ)
    (F : S.label → S.label → Prop) (n : ℕ) : Prop where
  rows : ∃ U : Fin n → Finset (Finset S.label),
    (∀ ⦃r r'⦄, r < r' → ∀ i ∈ U r, ∀ j ∈ U r',
      Guard.band S i < Guard.band S j ∨ Jump η (t i) (t j)) ∧
    ∀ x y, F x y → ∀ r, ∃ i ∈ U r, ∃ z, Pinned S a t w ε s i x y z

def Trial (K c ε η J : ℝ) (n m : ℕ) (f : ℕ → ℕ) :=
  ∀ q (S : Sample R3 χ) a t w (tag : Keys S n) axis s F, Plan S K c ε η J a t w tag axis →
    Ready S a t w ε η s F (m+1) → Sparse univ F q (f (levels S.n))

theorem trial (P : Angles χ) (pc : 0 < c) (high : 100*c ≤ (P.atQ 0).δ)
    (K ε η J : ℝ) (n : ℕ) : ∃ m f, Slow f ∧ Trial (χ:=χ) K c ε η J n m f := by
  obtain ⟨m,f,l,g⟩ := run P pc high ε η J n
  refine ⟨m,f,l,?_⟩
  rintro q S a t w tag axis s F p ⟨U,sep,ok⟩
  refine g q S t w tag axis s (Pinned S a t w ε s)
    (fun i j => Guard.band S i < Guard.band S j ∨ Jump η (t i) (t j)) F
    ⟨p.criteria,p.unit,fun _ _ _ _ h => h.toPin,?_⟩ U sep ok
  intro i j x y z x' y' z' u k h h' u₁ u₂
  exact p.later h h' u₁ u₂ (k:=k)

end
end Voronoi.Scales
