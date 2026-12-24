import Voronoi.Clusters.Core

/-!
# Supplying both geometric tests at a cluster
-/

namespace Voronoi.Clusters

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs TwoScales
variable {D₀ : S.label → Prop} {w : Finset S.label → ℝ} {Y₀ : Finset S.label → R3}

namespace Chart

variable (p : Chart S D₀ a t K η δ B)
include p

theorem short (e : S.Hit i x y) (l : D₀ x ∧ D₀ y) :
    Wide S a K i x y := by
  refine ⟨?_,p.width e l.1 l.2,p.width e.symm l.2 l.1⟩
  obtain ⟨Z,d,g⟩ := p.anchor i e.mem
  have b := (g.span e l.1 l.2).2.1
  exact (mul_le_mul_of_nonneg_left b (by have := p.setup.pos; positivity :
    0 ≤ 1000000000*K)).trans (by linarith only [g.small])

theorem ready (b : Factor K B M η) (r : Chords.Room (1/20) δ B A J R)
    (le : η ≤ (1/20)^2/10000) (e : S.Hit i x y) (h : ¬ (D₀ x ∧ D₀ y)) (O : R3)
    (small : ‖(S.inUnits O one_pos).Q i x‖ ≤ η*(S.inUnits O one_pos).d i) :
    Chords.Ready (S.inUnits O one_pos) (1/20) B η i x y := by
  have v : (S.inUnits O one_pos).Hit i x y := ⟨e.mem,e.left,e.right,e.ne⟩
  by_cases f : D₀ x
  · obtain ⟨u,m,d,z⟩ := p.mate i e.mem x e.left f
    have q : S.Hit i x u := ⟨e.mem,e.left,m,d⟩
    refine b.ready (S:=S.inUnits O one_pos) (shifted p.setup O) (p.limits.shift O) r
      (u:=u) ⟨e.mem,e.left,m,d⟩ v (moved_long (p.sep e h) O) small ?_ ?_
    · rw [moved_len,Chords.moved_d]
      exact p.tiny q f z
    rw [moved_side,Chords.moved_d]
    exact p.width q.symm z f
  refine (p.limits.shift O).isolated r v (small.trans (mul_le_mul_of_nonneg_right le
    ((S.inUnits O one_pos).positive_d _ v.mem).le)) small ?_
  intro z m d
  exact moved_long (p.sep ⟨e.mem,e.left,m,d⟩ (fun w => f w.1)) O

theorem long (b : Factor K B M η) (r : Chords.Room (1/20) δ B A J R)
    (le : η ≤ (1/20)^2/10000) (e : S.Hit i x y) (h : ¬ (D₀ x ∧ D₀ y)) :
    Long S (1/20) B η i x y :=
  fun O => ⟨p.ready b r le e h O,p.ready b r le e.symm (fun w => h w.symm) O⟩

end Chart

end
end Voronoi.Clusters
