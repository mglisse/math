import Voronoi.Powers.Rings
import Voronoi.Powers.Path

/-!
# Reading the two ends of the selected paths together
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
variable {D₁ : Finset S.label → ℝ} {L₁ : Finset S.label → S.label → S.label → ℝ}
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open SpatialTree
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀} {p q₀ Z₀ : Node f}
variable {p₁ q₁ : ↥S.M → Node f} {z₀ : Finset S.label → Finset S.label → ℕ}
open TwoScales Stations
variable {w : Node f → ℕ} {I : Finset (S.label × S.label)} {D₀ : ℕ}
variable {B₀ : Stations.Data S.label} {g : ℕ → ℕ}

/-- A path carries one observation at the upper scale and one at each
edge's own scale, at any intervening node on the path. -/
structure Scan (S : Sample R3 χ) (D₁ : Finset S.label → ℝ)
    (L₁ : Finset S.label → S.label → S.label → ℝ)
    (i : Finset S.label) (p q₀ : Node f) : Prop where
  low : p ≤ q₀
  first : ∀ x ∈ i, p.Near 32 (D₁ i) (S.Q i x)
  see : ∀ ⦃x y⦄, S.Hit i x y → ∃ z : Node f, p ≤ z ∧ z ≤ q₀ ∧
    TwoScales.Entry S i x y 32 (L₁ i x y) z

theorem Segment.scan (h : Segment S m b₀' i p q₀) :
    Scan S (top S m b₀') (fun i _ _ => S.d i) i p q₀ := by
  refine ⟨h.low,h.first,?_⟩
  intro x y g
  refine ⟨q₀,h.low,le_rfl,g,?_,fun z l => h.last z (g.mem_of l)⟩
  rw [ShortPairs.length,← dist_eq_norm]
  exact (S.s.mark _ g.mem).spread _ g.right _ g.left

theorem tables (o : Branches.Traversal w)
    (s : ∀ i, Scan S D₁ L₁ i.val (p₁ i) (q₁ i))
    (a₁ : Fin n₀ → I → ↥S.M) (hit : ∀ r e, e.val ∈ two (a₁ r e).val)
    (ord : ∀ i j, i < j → ∀ e v, w (q₁ (a₁ i e)) < w (p₁ (a₁ j v)))
    (pr : 1 ≤ R) (ne : I.Nonempty)
    (pack : Spatial.Packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2) D₀)
    (size : Anchors.amount 0 D₀ (q+1) ≤ n₀) :
    ∃ O W₀, ∃ d : Annuli q (TwoScales.ratio 32 R),
      Rings S D₁ L₁ O (fun x y => (x,y) ∈ I) W₀ R d := by
  letI : Nonempty ↥I := Finset.nonempty_coe_sort.mpr ne
  have pickNode (r) (e : I) := (s (a₁ r e)).see (x:=e.val.1) (y:=e.val.2)
    (Sample.hit (mem_occurrences.mpr ⟨(a₁ _ _).property,hit r e⟩))
  choose atNode inPath before entry using pickNode
  let A (r) (z : ↥I × Bool) := if z.2 then p₁ (a₁ r z.1) else atNode r z.1
  have both (r) (z : ↥I × Bool) : p₁ (a₁ r z.1) ≤ A r z ∧ A r z ≤ q₁ (a₁ r z.1) := by
    unfold A
    split
    · exact ⟨le_rfl,(s _).low⟩
    exact ⟨inPath r z.1,before r z.1⟩
  have order (i j) (h : i < j) (u v) : w (A i u) < w (A j v) :=
    (o.mono (both i u).2).trans_lt ((ord i j h u.1 v.1).trans_le (o.mono (both j v).1))
  obtain ⟨O,d,b,read⟩ := Node.rings o order (ratio_big (by norm_num) pr) pack size
  have pick (x y) (m : (x,y) ∈ I) : ∃ e : I, e.val = (x,y) := ⟨⟨_,m⟩,rfl⟩
  choose! k eq using pick
  let W₀ : Chords.Table S q := fun t x y => (a₁ (b t) (k x y)).val
  have see (x y) (g : (x,y) ∈ I) (t : Fin q) : S.Hit (W₀ t x y) x y := by
    have u := hit (b t) (k x y)
    rw [eq x y g] at u
    exact Sample.hit (mem_occurrences.mpr ⟨(a₁ _ _).property,u⟩)
  refine ⟨O,W₀,d,⟨by norm_num,pr,?_⟩,?_⟩
  · intro x y g t
    have m := entry (b t) (k x y)
    rw [eq x y g] at m
    exact ⟨m.hit,m.chord,fun z l => read t (k x y,false) (by norm_num) _ (m.near z l)⟩
  intro x y g t
  exact (read t (k x y,true) (by norm_num : (0:ℝ) ≤ 32) _
    ((s (a₁ (b t) (k x y))).first x (see x y g t).left)).size

theorem steps (V : Motion χ) (o : Branches.Traversal w)
    (s : ∀ i, Scan S D₁ L₁ i.val (p₁ i) (q₁ i))
    (p : Ready S D₁ L₁ c ε η J a t B₀)
    (test : AngleTest (χ:=χ) c n g)
    (large : 201 ≤ R) (step : 20100 < ε/100000*R)
    (pack : Spatial.Packing (R3 × ℝ) (64*TwoScales.ratio 32 R+2) D₀)
    (size : Anchors.amount 0 D₀ (words V (Powers.rows V n)+1) ≤ n₀) :
    Branches.Steps (fun i : ↥S.M => i.val) p₁ q₁ w n₀ (expense V n g (levels S.n)) := by
  intro I r hit ord
  rcases I.eq_empty_or_nonempty with h|h
  · intro p; simp [h]
  obtain ⟨O,W₀,d,z⟩ := tables o s r hit ord (by linarith only [large]) h pack size
  exact graph (π₀:=id) (name:=fun x _ => x) V p test large step z I fun e m => ⟨m,rfl,rfl⟩

end
end Voronoi.Powers
