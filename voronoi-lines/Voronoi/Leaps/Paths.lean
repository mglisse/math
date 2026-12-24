import Voronoi.Leaps.Graph

/-!
# The separated-path test with upper end as low as the width
-/

namespace Voronoi.Leaps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open ShortPairs Midpoints
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {f : Frame R3} {s₁ : Bool} {w : Finset S.label → ℝ}
open TwoScales Precision
variable {W₀ : Chords.Table S n₀} {B₀ : Stations.Data S.label} {π : ℕ → ℕ}
variable {o : S.label → S.label → Bool}
open SpatialTree
variable {X₀ : Finset R3} {b₁ : SpatialTree.Levels X₀} {D₀ M₀ : ℕ}
variable {ι : Type} {h m₀ : ι → Finset S.label} {p q : ι → Node b₁} {v₀ : Node b₁ → ℕ}

/-- Use only the selected short pair as the set of labels at each
appearance. The other winners remain present in the geometric comparisons. -/
structure Trails (S : Sample R3 χ) (a w : Finset S.label → ℝ) (f : Frame R3)
    (o : S.label → S.label → Bool) (h m₀ : ι → Finset S.label) (p q : ι → Node b₁) : Prop where
  low : ∀ i, p i ≤ q i
  good : ∀ i, ∀ e ∈ two (h i), Entry S a w f o (m₀ i) e.1 e.2
  first : ∀ i, ∀ e ∈ two (h i), (p i).Near 32 (w (m₀ i)) (S.Q (m₀ i) e.1)
  last : ∀ i, ∀ e ∈ two (h i), ∀ z, z = e.1 ∨ z = e.2 →
    (q i).Near 32 (length S (m₀ i) e.1 e.2) (S.Q (m₀ i) z)

theorem steps (V : Motion χ) (t₀ : Trails S a w f o h m₀ p q)
    (board : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η J a t B₀)
    (g : Stations.Caps S f) (test : Stations.AngleTest (χ:=χ) c M₀ π)
    (large : 201 ≤ R) (step : 20100 < ε/100000*R) (ord : Branches.Traversal v₀)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D₀)
    (sz : Anchors.amount 0 D₀ (size V M₀+1) ≤ n₀) :
    Branches.Steps h p q v₀ n₀ (cost V M₀ π (levels S.n)) := by
  intro I r hit gap
  rcases I.eq_empty_or_nonempty with u|u
  · intro p; simp [u]
  letI : Nonempty ↥I := Finset.nonempty_coe_sort.mpr u
  let A (j) (z : ↥I × Bool) := if z.2 then p (r j z.1) else q (r j z.1)
  have both (j) (z : ↥I × Bool) : p (r j z.1) ≤ A j z ∧ A j z ≤ q (r j z.1) := by
    unfold A
    split
    · exact ⟨le_rfl,t₀.low _⟩
    exact ⟨t₀.low _,le_rfl⟩
  have order (i j) (l : i < j) (u v) : v₀ (A i u) < v₀ (A j v) :=
    (ord.mono (both i u).2).trans_lt ((gap i j l u.1 v.1).trans_le (ord.mono (both j v).1))
  have large₀ : 1 ≤ R := by linarith only [large]
  obtain ⟨O,d,b,read⟩ := Node.rings ord order
    (ratio_big (by norm_num : (1:ℝ) ≤ 32) large₀) pack sz
  let F := fun x y => (x,y) ∈ I
  have pick (x y) (m : F x y) : ∃ e : I, e.val = (x,y) := ⟨⟨_,m⟩,rfl⟩
  choose! k eq using pick
  let T : Chords.Table S (size V M₀) := fun j x y => m₀ (r (b j) (k x y))
  have local₀ {x y} (l : F x y) (j) : (x,y) ∈ two (h (r (b j) (k x y))) := by
    have z := hit (b j) (k x y)
    rw [eq x y l] at z
    exact z
  have listed : Listed a w f o F T := fun _ _ l j => t₀.good _ _ (local₀ l j)
  have z : Powers.Rings S w (length S) O F T R d := by
    refine ⟨⟨by norm_num,large₀,?_⟩,?_⟩
    · intro x y l j
      refine ⟨(listed l j).hit,le_rfl,?_⟩
      intro z e
      exact read j (k x y,false) (by norm_num) _ (t₀.last _ _ (local₀ l j) _ e)
    intro x y l j
    exact (read j (k x y,true) (by norm_num : (0:ℝ) ≤ 32) _
      (t₀.first _ _ (local₀ l j))).size
  exact graph board g large test step V z listed I fun _ l => ⟨l,rfl,rfl⟩

end
end Voronoi.Leaps
