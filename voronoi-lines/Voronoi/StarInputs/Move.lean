import Voronoi.StarInputs.Pair

/-!
# Reading the two translated edge tests in the original coordinates
-/

namespace Voronoi.StarInputs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies PinnedRadii
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N X Y U V W O : R3} {a d r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q : ℕ} {β : Type} {name : S.label → S.label → β}
variable {I J : Fin n → Finset S.label} {g : RayGrid}
variable {I' J' : Fin (PinnedRadii.count g n) → Finset S.label} {m₀ : PinnedRadii.Color g n}

theorem prepare (f : S.Hit k x y) (near : dist (S.Q k x) O ≤ S.d k)
    (e : ∀ i, S.Hit (I i) x y) (r : ∀ i, Soft.Outer S c B ε (I i) x y)
    (s : ∀ i, R*S.d k ≤ S.d (I i)) (g : ∀ i j, i < j → R*S.d (I i) ≤ S.d (I j))
    (p : ∀ i, dist (S.Q (I i) x) O ≤ S.d k) (t : ∀ i j, dist (S.Q (I i) x) O ≤ ε*S.d (I j)) :
    Input (S.inUnits O one_pos) c B R ε x y k I := by
  refine ⟨⟨f.mem,f.left,f.right,f.ne⟩,?_,fun i => ⟨(e i).mem,(e i).left,(e i).right,(e i).ne⟩,
    fun i => r i O,?_,?_,?_,?_⟩
  · rw [translated_foot,← dist_eq_norm,moved_d]
    exact near
  · intro i
    rw [moved_d,moved_d]
    exact s i
  · intro i j h
    rw [moved_d,moved_d]
    exact g i j h
  · intro i
    rw [translated_foot,← dist_eq_norm,moved_d]
    exact p i
  intro i j
  rw [translated_foot,← dist_eq_norm,moved_d]
  exact t i j

theorem Gaps.shift (r : Gaps S R k l I J) (O : R3) :
    Gaps (S.inUnits O one_pos) R k l I J := by
  constructor <;> simp only [moved_d]
  · exact r.start
  · exact r.first
  · exact r.gap
  exact r.back

theorem radii (b : Setup S c B A K R D ε) (a : Keys S name K)
    (p : Input (S.inUnits O one_pos) c B R ε x y k I')
    (q : Input (S.inUnits O one_pos) c B R ε u z l J')
    (s : Coded g n (S.inUnits O one_pos) c B x y I' m₀)
    (t : Coded g n (S.inUnits O one_pos) c B u z J' m₀)
    (w : Gaps S R k l I' J') (e : x = u) (h : name x y = name u z)
    {i j : Fin n} (lt : i < j) :
    1000000*S.r (I' (takeRow m₀ i)) ≤ S.r (J' (takeRow m₀ j)) := by
  subst u
  have v := p.radii q (b.shift O) (w.shift O) s t (a.shift O) h lt
  change 1000000*(S.r (I' (takeRow m₀ i))/1) ≤ S.r (J' (takeRow m₀ j))/1 at v
  rwa [div_one,div_one] at v

end
end Voronoi.StarInputs
