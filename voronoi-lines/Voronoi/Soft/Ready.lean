import Voronoi.Soft.Tests

/-!
# The isolated endpoint and the endpoint in the cluster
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

namespace Chart
variable (p : Chart S D₀ a t K η δ B) (b : Parameters K B η) (room : Chords.Room (1/20) δ B A J R)
include p b room

theorem ready (e : S.Hit i x y) (h : ¬ (D₀ x ∧ D₀ y)) (O : R3)
    (bound : T ≤ η*(S.inUnits O one_pos).d i) (small : ‖(S.inUnits O one_pos).Q i x‖ ≤ T) :
    Chords.ReadyAt (S.inUnits O one_pos) (1/20) B (fun _ => T) i x y := by
  have v : (S.inUnits O one_pos).Hit i x y := ⟨e.mem,e.left,e.right,e.ne⟩
  have l := Clusters.moved_long (p.sep e h) O
  by_cases f : D₀ x
  · obtain ⟨u,m,d,z⟩ := p.mate i e.mem x e.left f
    have q : S.Hit i x u := ⟨e.mem,e.left,m,d⟩
    rw [Chords.moved_d] at bound
    have high : 17*B ≤ scale B := by unfold scale; linarith only [b.pb]
    rcases p.pair q f z with k|k
    · exact (p.lever b q f z k O).ready (Clusters.shifted p.setup O) b.pb high
        l small (by linarith only [bound])
    obtain ⟨d,r,_,a⟩ := p.opposite b q f z k
    refine (r.move O).ready (Clusters.shifted p.setup O) b.pb high (p.thin _ e.mem) l small ?_
    rw [Clusters.moved_len]
    linarith only [bound,a,p.tiny q f z,length_pos q]
  have tiny : Chords.Tiny (S.inUnits O one_pos) (1/20) i x :=
    (small.trans bound).trans (mul_le_mul_of_nonneg_right b.le
      ((S.inUnits O one_pos).positive_d _ v.mem).le)
  refine ⟨l,small,fun _ _ _ => .inl ?_⟩
  intro z m d
  exact (p.limits.shift O).partner room ⟨e.mem,e.left,m,d⟩ tiny
    (Clusters.moved_long (p.sep ⟨e.mem,e.left,m,d⟩ (fun w => f w.1)) O)

theorem outer (e : S.Hit i x y) (h : ¬ (D₀ x ∧ D₀ y)) :
    Outer S (1/20) B η i x y :=
  fun O _ z => ⟨p.ready b room e h O z,p.ready b room e.symm (fun w => h w.symm) O z⟩

end Chart

end
end Voronoi.Soft
