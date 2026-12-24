import Voronoi.Agreement.Weak
import Voronoi.OneBand.Costs
import Voronoi.Synchrony.Signals
import Voronoi.Breadth.Angular

/-!
# An angular graph test requiring comparisons only on incident edges
-/

namespace Voronoi.Synchrony

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {m l₀' : ℕ}

def reading (S : Sample R3 χ) (w : Finset S.label → ℝ) (i : Finset S.label) (x : S.label) :
    Reading := ⟨normal S i x,w i,S.r i⟩

structure LocalSteps (S : Sample R3 χ) (c ε η J s : ℝ) (w : Finset S.label → ℝ)
    (F : S.label → S.label → Prop) (n : ℕ) where
  setup : Setup c ε η J
  dir : Aligned S c
  cap : Common S c
  size : ∀ i ∈ S.M, S.d i ≤ w i
  row : Ribbon.Rows S F n
  which : Fin n → Edges F → S.label
  V : R3
  unit : ‖V‖ = 1
  pin : ∀ r e, Pin S ε s (w (row r e)) (row r e) e.val.1 e.val.2 (which r e)
  order : ∀ ⦃r r'⦄, r < r' → ∀ ⦃x e f⦄, touches x e → touches x f →
    Reading.Separated c V (reading S w (row r e) (which r e)) (reading S w (row r' f) (which r' f))
  same : ∀ ⦃r r'⦄, r < r' → ∀ e,
    Clearance c s (S.r (row r e)) (S.r (row r' e))
      (normal S (row r e) (which r e)) (normal S (row r' e) (which r' e))

theorem LocalSteps.graph {j₀ : ℕ} (P : Angles χ) (q : ℕ) (p : Net m)
    (g : WideGap c (P.atQ 0).K K) (high : 100*c ≤ (P.atQ 0).δ)
    (pack : Spatial.Packing ℝ K N₀)
    (d₀ : LocalSteps S c ε η J s w F (Agreement.need (j₀+1) (n*2+1))) (size : amount N₀ (P.atQ 0).b ≤ n) :
    Sparse univ F q (Agreement.fees (Fintype.card (Reading.Key m)) (j₀+1) (n*2+1) (levels S.n) *
      P.labels (levels S.n)) := by
  let f := fun t e => reading S w (d₀.row t e) (d₀.which t e)
  let a := fun k t e => Reading.lo p c d₀.V (f t e) k
  let b := fun k t e => Reading.hi p c d₀.V (f t e) k
  have r (t) (e) : 0 < (f t e).r := S.positive_r _ (d₀.pin t e).hit.mem
  have d (t) (e) : 0 < (f t e).D :=
    (S.positive_d _ (d₀.pin t e).hit.mem).trans_le (d₀.size _ (d₀.pin t e).hit.mem)
  refine Agreement.weak (r:=j₀+1) (b:=n*2+1) (card_univ.symm.trans_le S.rank_size) a b (fun k i e =>
    Reading.valid p d₀.setup.pos (d i e) (r i e) k) ?_ ?_
  · intro k i j lt x e f u v
    exact Reading.project p d₀.setup.pos (d₀.order lt u v) k
  intro T ok
  let G := fun x y => ∃ a : F x y, T ⟨(x,y),a⟩
  let E (e : Edges G) : Edges F := ⟨e.val,e.property.choose⟩
  let i := fun t (e : Edges G) => d₀.row (Agreement.kept (j₀+1) t) (E e)
  let z := fun t (e : Edges G) => d₀.which (Agreement.kept (j₀+1) t) (E e)
  let v := fun t (e : Edges G) => Reading.t d₀.V (f (Agreement.kept (j₀+1) t) (E e))
  refine Steps.graph (s:=s) (F:=G) (w:=w) (ε:=ε) (η:=η) (J:=J) P q g high pack
    ⟨d₀.setup,d₀.dir,d₀.cap,d₀.size,i,z,v,fun t e => d₀.pin _ _,?_,
      fun _ _ h e => d₀.same (show Agreement.kept (j₀+1) _ < Agreement.kept (j₀+1) _ from
        Nat.lt_of_le_of_lt (Nat.le_add_right ..) (Agreement.following (j₀+1) h)) (E e)⟩ size
  intro i j lt e f
  exact Reading.swing p d₀.setup.pos d₀.unit (r _ _)
    (fun k => ok k lt e.property.choose_spec f.property.choose_spec)


/-- Once the constants are fixed, one number of steps works for
all sample sizes. The loss is a polynomial in the iterated logarithm. -/
theorem local_test_at {j₀ : ℕ} (P : Angles χ)
    (pz : Agreement.Bound j₀ P.labels) (pc : 0 < c) (high : 100*c ≤ (P.atQ 0).δ) :
    ∃ (l : ℕ) (f : ℕ → ℕ), Agreement.Bound j₀ f ∧ ∀ q (S : Sample R3 χ) ε η J s w F,
      LocalSteps S c ε η J s w F (l+1) → Sparse univ F q (f (levels S.n)) := by
  obtain ⟨K,g⟩ := wide_gap pc (P.atQ 0).K
  obtain ⟨D,pack⟩ := Spatial.packing ℝ K
  obtain ⟨m,⟨p⟩⟩ := net
  let n := amount D (P.atQ 0).b
  refine ⟨Agreement.need (j₀+1) (n*2+1)-1,_,(Agreement.Bound.sync (Fintype.card (Reading.Key m)) j₀ (n*2+1)).mul pz,?_⟩
  intro q S ε η J s w F l
  rw [Nat.sub_add_cancel (by unfold Agreement.need; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _) : 1 ≤ Agreement.need (j₀+1) (n*2+1))] at l
  exact l.graph (j₀:=j₀) P q p g high pack le_rfl

theorem local_test (P : Angles χ) (pc : 0 < c) (high : 100*c ≤ (P.atQ 0).δ) :
    ∃ (l : ℕ) (f : ℕ → ℕ), Slow f ∧ ∀ q (S : Sample R3 χ) ε η J s w F,
      LocalSteps S c ε η J s w F (l+1) → Sparse univ F q (f (levels S.n)) := by
  obtain ⟨n,f,s,h⟩ := local_test_at P P.slow.iterated pc high
  exact ⟨n,f,s.slow,h⟩

end
end Voronoi.Synchrony
