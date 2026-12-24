import Voronoi.Ticks.Levels
import Voronoi.Sight.Select

/-!
# Choosing compatible levels by a bounded partition
-/

namespace Voronoi.Ticks

open Finset
open scoped Classical
noncomputable section

variable {x y z a b : ℝ} {i j k l u v q : ℤ} {m n h : ℕ}
variable {o w C D e r G : ℤ} {B : ℕ}
variable {ι : Type} {I J : Finset ι} {s t : ι} {Q d : ι → ℤ}

/-- Data common to one color class. -/
structure Chart (I : Finset ι) (Q d : ι → ℤ) (o : ℤ) : Prop where
  good : ∀ s ∈ I, Index (Q s) (index (Q s))
  free : ∀ s ∈ I, Clear (index (Q s)) (d s) o
  far : ∀ s ∈ I, ∀ t ∈ I, index (Q s) < index (Q t) → index (Q s)+100 ≤ index (Q t)
  bins : ∀ s ∈ I, ∀ t ∈ I, bin (Q s) (index (Q s)) = bin (Q t) (index (Q t))
  mults : ∀ s ∈ I, ∀ t ∈ I, multiplier (index (Q s)) (d s) o % period =
    multiplier (index (Q t)) (d t) o % period

theorem Chart.sub (u : Chart I Q d o) (j : J ⊆ I) : Chart J Q d o :=
  ⟨fun _ a => u.good _ (j a),fun _ a => u.free _ (j a),
   fun _ a _ b => u.far _ (j a) _ (j b),fun _ a _ b => u.bins _ (j a) _ (j b),
   fun _ a _ b => u.mults _ (j a) _ (j b)⟩

abbrev Color := Bool × Fin 100 × Fin 67108864 × Fin 72057594037927936

def shade (B : ℕ) (u : Bool) : ℤ := if u then period*unit B else 0

def color (B : ℕ) (q d : ℤ) : Color :=
  let n := index q
  let u := decide (¬ Clear n d 0)
  (u,Fin.ofNat 100 n,Fin.ofNat 67108864 (bin q n).toNat,
    Fin.ofNat 72057594037927936 (multiplier n d (shade B u) % period).toNat)

theorem clean (p : index q ≤ B) :
    Clear (index q) D (shade B (color B q D).1) := by
  rcases shifted D p with u|u
  · simp [shade,color,u]
  by_cases a : Clear (index q) D 0
  · simp [shade,color,a]
  simpa [shade,color,a] using u

theorem fin_bin (p : Index q n) :
    ((Fin.ofNat 67108864 (bin q n).toNat).val : ℤ) = bin q n := by
  change (((bin q n).toNat % 67108864 : ℕ) : ℤ) = _
  have := p.bin_range
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem fin_mult (v : ℤ) :
    ((Fin.ofNat 72057594037927936 (v % period).toNat).val : ℤ) = v % period := by
  change (((v % period).toNat % 72057594037927936 : ℕ) : ℤ) = _
  unfold period
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem paint (d : ι → ℤ) (p : ∀ s ∈ I, 1099511627776 ≤ Q s) :
    Sight.Select I (Fintype.card Color) (fun J => ∃ o, Chart J Q d o) := by
  let B := I.sup fun s => index (Q s)
  let f := fun s => color B (Q s) (d s)
  apply Sight.select (card_le_univ (I.image f))
  rintro J j ⟨s,a⟩ same
  let o := shade B (f s).1
  have shift : ∀ t ∈ J, o = shade B (f t).1 := fun t b => by change shade B (f s).1 = _; rw [same _ a _ b]
  have z : ∀ t ∈ J, Index (Q t) (index (Q t)) := fun _ b => index_ok (p _ (j b))
  refine ⟨o,z,?_,?_,?_,?_⟩
  · intro t b
    rw [shift t b]
    exact clean (le_sup (f:=fun i => index (Q i)) (j b))
  · intro t b u c
    exact residue _ _ (congrArg (fun w : Color => w.2.1.val) (same _ b _ c))
  · intro t b u c
    rw [← fin_bin (z t b),← fin_bin (z u c)]
    exact congrArg (fun w : Color => (w.2.2.1.val : ℤ)) (same _ b _ c)
  intro t b u c
  rw [← fin_mult,← fin_mult (multiplier (index (Q u)) ..)]
  conv_lhs => rw [shift t b]
  conv_rhs => rw [shift u c]
  exact congrArg (fun w : Color => (w.2.2.2.val : ℤ)) (same _ b _ c)

end
end Voronoi.Ticks
