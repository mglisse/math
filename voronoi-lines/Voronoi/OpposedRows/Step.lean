import Voronoi.OpposedRows.Gaps

/-!
# Two contacts move outward from a single station
-/

namespace Voronoi.OpposedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

theorem left (p : Ordered T V E U σ 4) (eq : f.e = axis U (σ false))
    (w : Walk V E x 4 y) (l : i < j) (a : Bool) :
    inner ℝ (contact T i x a) f.e < inner ℝ (contact T j y false) f.e := by
  rw [eq,coord,coord]
  exact p w l a false

theorem right (p : Ordered T V E U σ 4) (eq : f.e = axis U (σ false))
    (opp : σ true ≠ σ false) (w : Walk V E x 4 y) (l : i < j) (a : Bool) :
    inner ℝ (contact T j y true) f.e < inner ℝ (contact T i x a) f.e := by
  have neg : σ true = !(σ false) := by
    revert opp
    cases σ true <;> cases σ false <;> simp
  have q := p w l a true
  rw [neg,Travel.read_flip,Travel.read_flip,neg_lt_neg_iff] at q
  rw [eq,coord,coord]
  exact q

theorem inside (p : Seen T V E L) (u : High S U D)
    (w : Ordered T V E U σ 4) (opp : σ true ≠ σ false)
    (eq : f.e = axis U (σ false)) (pole : Pole S f.N)
    (v : Walk V E x 4 y) (l : i < j) :
    RisingRows.Inside f (inner ℝ (contact T i x false) f.e) (HeightPaths.Roof.flat (202*D))
      (S.X (T.X j y)) (contact T j y false) (contact T j y true) := by
  have h := p.outer _ v.last j
  exact RisingRows.Inside.flat (left w eq v l false) (right w eq opp v l false)
    (u.low f.normN h.mem h.left) (u.low f.normN h.mem h.right) (u.above f.normN pole h.mem h.left)

theorem ahead (p : Seen T V E L) (u : High S U D)
    (w : Ordered T V E U σ 4) (g : Spread T V E) (opp : σ true ≠ σ false)
    (eq : f.e = axis U (σ false)) (pole : Pole S f.N)
    (v : Walk V E x 4 y) (l : i < j) :
    RisingRows.Ahead f (S.X (T.X i x)) (contact T i x false) (contact T i x true)
      (S.X (T.X j y)) (contact T j y false) (contact T j y true) := by
  have h := p.outer _ v.root i
  have t := p.outer _ v.last j
  exact ⟨u.rise f.normN pole h.mem h.left t.mem t.left (g v l),
    left w eq v l false,neg_lt_neg (right w eq opp v l true)⟩

end
end Voronoi.OpposedRows
