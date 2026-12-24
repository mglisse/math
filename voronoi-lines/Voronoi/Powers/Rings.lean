import Voronoi.Powers.Blocks

/-!
# Two bounds from a single annulus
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
open Stations
variable {B₀ : Stations.Data S.label} {I : Finset (Finset S.label)} {f : ℕ → ℕ}
variable {u₀ v₀ : Bool} {A₀ : Fin n → S.label → S.label → Finset S.label}
open Copies
variable {W₀ : Chords.Table S n₀} {e : Bool}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

open TwoScales

/-- All the edge observations lie in the prescribed annuli. From the upper
endpoints we use only a bound on the enlarged diameters. -/
structure Rings (S : Sample R3 χ) (D₁ : Finset S.label → ℝ)
    (L₁ : Finset S.label → S.label → S.label → ℝ) (O : R3)
    (F : S.label → S.label → Prop) (W₀ : Chords.Table S n₀) (R : ℝ)
    (d : Annuli n₀ (ratio 32 R)) : Prop where
  table : Table S O F L₁ W₀ 32 R d
  first : ∀ ⦃x y⦄, F x y → ∀ t, D₁ (W₀ t x y) ≤ 32*d.hi t

theorem Rings.gaps {d : Annuli n₀ (ratio 32 R)}
    (z₀ : Rings S D₁ L₁ O F W₀ R d)
    (o : Fin q ↪o Fin n₀) (sub : ∀ ⦃x y⦄, G x y → F x y)
    (near : ∀ ⦃x y⦄, G x y → ∀ t,
      tag S O L₁ W₀ (some e) (o t) x y) :
    Spaced S (fun i => R*D₁ i) L₁ G (Chords.pass W₀ o) := by
  intro r r' lt x y u v l h
  have a₀ := (z₀.table.see (sub h) (o r')).low (e:=e) (near h r')
  have g := d.gaps (o.strictMono lt)
  unfold TwoScales.ratio at g
  have pos := one_pos.trans_le z₀.table.pr
  change R*D₁ (W₀ (o r) x y) ≤ L₁ (W₀ (o r') u v) u v
  linarith only [g,a₀,mul_le_mul_of_nonneg_left (z₀.first (sub l) (o r)) pos.le,
    mul_pos pos (d.hi_pos (o r))]

def expense (V : Motion χ) (n : ℕ) (f : ℕ → ℕ) :=
  TwoScales.cost V (Powers.rows V n) (Powers.cost V n f)

theorem expense_slow (V : Motion χ) (n : ℕ) (p : Slow f) : Slow (expense V n f) :=
  TwoScales.slow_cost V _ (Powers.slow V n p)

theorem graph (V : Motion χ) (p : Ready S D₁ L₁ c ε η J a t B₀)
    (test : AngleTest (χ:=χ) c n f)
    (large : 201 ≤ R) (step : 20100 < ε/100000*R)
    {W₀ : Chords.Table S (words V (Powers.rows V n))}
    {d : Annuli (words V (Powers.rows V n)) (ratio 32 R)}
    (z₀ : Rings S D₁ L₁ O F W₀ R d) :
    Price π₀ name F (expense V n f (levels S.n)) := by
  refine Price.steps (m:=V.need+Powers.rows V n) (tag S O L₁ W₀)
    (Nat.lt_succ_self _) (fun x y _ r => cover S O L₁ W₀ r x y) ?_
  intro key o
  let W := fun x y => F x y ∧ ∀ t, tag S O L₁ W₀ key (o t) x y
  have b : ∀ ⦃x y⦄, W x y → F x y := fun _ _ h => h.1
  cases key with
  | none =>
    exact (z₀.table.move V (by omega) o b (fun _ _ h => h.2)).grow (Nat.le_add_right _ _)
  | some e =>
    have g := z₀.gaps (e:=e) o b (fun _ _ h => h.2)
    have pin := z₀.table.pin (e:=e) o b (fun _ _ h => h.2)
    have d (i) (mi : i ∈ S.M) : S.d i ≤ D₁ i := by
      linarith only [p.limits.high mi,diameter_le p.measured mi,p.measured.pt _ mi]
    have gross : TwoScales.Pinned S O W (fun i _ _ => S.d i) (Chords.pass W₀ o) R e := by
      refine ⟨pin.hit,fun _ _ h t => le_trans (pin.small h t) (p.limits.short (pin.hit h t)),
        fun _ _ h t z l => (pin.near h t z l).trans (mul_le_mul_of_nonneg_left
          (p.limits.short (pin.hit h t)) zero_le_two),?_⟩
      intro x y u v l h t s lt
      exact (mul_le_mul_of_nonneg_left (d _ (pin.hit l t).mem) (by linarith only [large] : 0 ≤ R)).trans
        ((g lt l h).trans (p.limits.short (pin.hit h s)))
    have span : Spaced S D₁ L₁ W (Chords.pass W₀ o) := by
      intro r r' lt x y u v l h
      have mi := (pin.hit l r).mem
      exact (le_mul_of_one_le_left ((S.positive_d _ mi).le.trans (d _ mi)) z₀.table.pr).trans (g lt l h)
    exact (blocks (π₀:=π₀) (name:=name) V p test large step (by omega) gross span).grow
      (Nat.le_add_left _ _)

end
end Voronoi.Powers
