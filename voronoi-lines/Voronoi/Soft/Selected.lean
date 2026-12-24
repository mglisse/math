import Voronoi.Soft.Pairs

/-!
# Fixing the color of the isolated line
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}
variable {D₀ : S.label → Prop}

def Selected (K η : ℝ) (S : Sample R3 χ) := ∀ i ∈ S.M,
  Large S K i ∧ ∃ x y z, Clusters.Cut S K η i x y z

theorem build (t : Threshold D K B) (cap : 1000000000*(factor (2*K))^2*η ≤ 1) (l : ∀ i ∈ S.M, Large S D i)
    (b : ∀ i ∈ S.M, ∃ x y z, Clusters.Cut S D η i x y z ∧ Clusters.Away S z = D₀) :
    Patches (2*K) η B S := by
  obtain ⟨a,p,w⟩ := Paths.measurements (S:=S) (d₀:=S.d) (h₀:=fun i => Visits.width S i i)
    (fun i m => ⟨rfl,Visits.measured i (card_pos.mp (by rw [S.s.size i m]; omega))⟩)
  refine ⟨D₀,a,_,⟨?_,?_,?_,?_,?_,?_⟩,p⟩
  · intro i h
    obtain ⟨x,y,z,c,rfl⟩ := b i h
    have f := c.anchor
    refine ⟨_,_,f.pos,?_,f.all,?_⟩
    · have h₀ := le_mul_of_one_le_left (length_pos c.hit).le c.big
      have u := h₀.trans c.tiny
      linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1000000000*(factor (2*K))^2),
        mul_le_mul_of_nonneg_right cap (S.positive_d _ h).le]
    intro u v e m n
    obtain ⟨z,l,w⟩ := f.span e m n
    refine ⟨z,?_,w⟩
    unfold factor
    linarith only [l,length_pos e,mul_le_mul_of_nonneg_right t.high (length_pos c.hit).le]
  · intro i u v e
    obtain ⟨x,y,z,c,rfl⟩ := b i e.mem
    exact c.one e
  · intro i u v e
    obtain ⟨x,y,z,c,rfl⟩ := b i e.mem
    exact c.sep e
  · intro i h u _ _
    obtain ⟨x,y,z,c,rfl⟩ := b i h
    exact c.mate u
  · intro i u v e
    obtain ⟨x,y,z,c,rfl⟩ := b i e.mem
    exact fun m n => (c.rest _ (c.keep e.left m) _ (c.keep e.right n)).trans c.tiny
  intro i u v e m n
  obtain ⟨x,y,z,c,rfl⟩ := b i e.mem
  exact both t cap (w _ e.mem).1 c (l i e.mem) e m n

theorem selected {Λ : (ℕ → ℕ) → Prop} [Costs Λ] (t : Threshold D K B) (cap : 1000000000*(factor (2*K))^2*η ≤ 1)
    (h : Guard.Bound (χ:=χ) (Patches (2*K) η B) Λ) :
    Guard.Bound (χ:=χ) (Selected D η) Λ := by
  refine h.partition 4 ?_
  intro S s
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! x y z b using fun i m => (s i m).2
  let c := S.color ∘ z
  refine ⟨_,c,(card_le_univ _).trans ?_,?_⟩
  · rw [Fintype.card_fin]; exact Nat.add_le_add_right S.small 2
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine build (D₀:=Clusters.Away S (z i)) t cap (fun _ m => (s _ (sub m)).1) ?_
  intro j l
  refine ⟨_,_,_,(b _ (sub l)).sub sub l,?_⟩
  funext u
  change (S.color u ≠ c j) = (S.color u ≠ c i)
  rw [(mem_fiber.mp l).2]

end
end Voronoi.Soft
