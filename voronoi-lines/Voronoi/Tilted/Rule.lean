import Voronoi.Tilted.Small

/-!
# A width or a direction gap for each short pair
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

def Rule (n : ℕ) (S : Sample R3 χ) := ∀ i ∈ S.M, i.card = 3 ∧ ∀ x y, S.Hit i x y →
  ShortAt S i x y → S.d i ≤ (2*S.d i/Visits.width S i i)^n*width S i x y ∨
    Open n S i x y

theorem Rule.sub (h : Rule n S) {I : Finset (Finset S.label)} (d : I ⊆ S.M) :
    Rule n (S.within I d) :=
  fun i mi => ⟨(h i (d mi)).1,fun _ _ l => (h i (d mi)).2 _ _
    ⟨d l.mem,l.left,l.right,l.ne⟩⟩

theorem stable (n : ℕ) : Flight.Stable (χ:=χ) (Rule n) := by
  constructor
  · intro S h I d
    exact Rule.sub h d
  intro S h N i mi
  refine ⟨(h i mi).1,?_⟩
  intro x y g l
  have v : Visits.width (Bundle.orient S N) i i = Visits.width S i i := by
    apply iSup_congr
    intro w
    exact congrArg norm (Clusters.side_face S N i w.1.val w.2.val)
  have f : Bundle.gap ((Bundle.orient S N).L x).u ((Bundle.orient S N).L y).u =
      Bundle.gap (S.L x).u (S.L y).u := Flight.gap_face (S.L y) (S.L x) N
  rw [Open,v,width,Clusters.side_face,Clusters.side_face,f]
  rw [ShortAt,Clusters.len_face] at l
  exact (h i mi).2 x y ⟨mi,g.left,g.right,g.ne⟩ l

theorem Rule.angle (h : Rule n S) (no : ¬Enough n S i)
    (e : S.Hit i x y) (l : ShortAt S i x y) : Open n S i x y := by
  obtain ⟨sz,j⟩ := h _ e.mem
  rcases j _ _ e l with b|b
  · have g := pow_le_pow_right₀ (one_le_two.trans (ratio_low e.mem)) (by omega : n ≤ 2*n+100)
    exact False.elim ((fails sz no e l).not_ge (b.trans
      (mul_le_mul_of_nonneg_right g (le_max_of_le_left (norm_nonneg _)))))
  exact b

end
end Voronoi.Tilted
