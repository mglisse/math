import Voronoi.Descent.Pinned

/-!
# The spatial order with a length borrowed from a smaller ball
-/

namespace Voronoi.Descent

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

namespace Plan
variable (p : Plan S c ε η J K U w sign)
include p

theorem blocks (V : Motion χ) (q : ℕ) (test : Direct (χ:=χ) (n+1) f)
    (u : Spacing 4 ε M)
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*w i)
    (A₁ : Nearest.Series S w (steps V (reserve n)) M) :
    Sparse univ A₁.record q (price V (fee n f) (levels S.n)) := by
  have large : 40200 ≤ ε*M := by linarith only [u.jump]
  refine breakup V q p.setup.pe (p.setup.ec.trans p.setup.cap) u.big large
    (fun _ m => p.positive m) size (fun s i x y z => Pin S ε s (w i) i x y z) ?_ ?_ A₁
  · intro s i x y z k hit hz h small earlier low
    have r := p.positive earlier.mem
    refine ⟨hit,hz,by linarith only [h,low,r],?_,small⟩
    intro v b
    exact ((S.L v).sizes (S.X k)).1.trans
      (by change ‖S.Q k v‖ ≤ s; linarith only [size _ earlier.mem _ (earlier.mem_of b),low,r])
  intro s A F sub g cover
  exact p.pinned q test A (fun _ _ lt _ a _ b =>
    (mul_le_mul_of_nonneg_right u.high (p.positive (sub _ a)).le).trans (g lt _ a _ b).le) cover

theorem tasks (V : Motion χ) (test : Direct (χ:=χ) (n+1) f) (u : Spacing 4 ε M) :
    Tasks S id w (fun _ => True) (levels S.n) (steps V (reserve n)) (price V (fee n f)) M := by
  have gauge : Gauge S id w :=
    ⟨fun _ h => p.positive h,(ordinary S).expand,(ordinary S).along,
      fun _ h _ x _ y => ((ordinary S).spread _ h _ x _ y).trans (p.fit h)⟩
  refine ⟨gauge,?_,fun _ _ _ _ _ _ _ _ => represents trivial⟩
  intro i _ x _ I sub fit A
  refine ((p.shift (S.Q i x)).sub sub).blocks V _ test u ?_ A
  intro j hj y hy
  change ‖(S.inUnits (S.Q i x) one_pos).Q j y‖ ≤ _
  rw [Bundle.translated_foot,← dist_eq_norm]
  exact fit _ hj _ hy

end Plan

end
end Voronoi.Descent
