import Voronoi.TwinPaths.Fan

/-!
# At most one piece can reach both ends of a list
-/

namespace Voronoi.TwinPaths

open Finset Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q H K M N : ℕ}
variable {f g x y : ℕ → ℕ} {R S : ℕ → ℕ → Prop}
open Repetition (row span row_low row_high)

theorem Touch.excludes (z : Touch a b d) (x : a < b) (y : c < d) (t : b ≤ c) :
    ¬Touch c d a := by
  intro p
  let i := index a b
  let j := index c d
  have v : row j a = row j c := p
  have w : row i d = row i a := z
  rcases lt_trichotomy i j with l|l|l
  · have r : row i c = row i d :=
      (Nat.div_le_div_right y.le).antisymm (w.le.trans (Nat.div_le_div_right (x.le.trans t)))
    exact (divides y).ne (le_refl j) (same_block (i:=i+1) r l)
  · have r := (divides x).2.2
    have s := (divides y).2.1
    have e : row i b = row j c := by
      rw [← show row i a = row i b from (divides x).1,l,v]
    change Repetition.mid i (row i b) < b at r
    change c ≤ Repetition.mid j (row j c) at s
    rw [e,l] at r
    omega
  have r : row j a = row j b :=
    (Nat.div_le_div_right x.le).antisymm ((Nat.div_le_div_right t).trans v.ge)
  exact (divides x).ne (le_refl i) (same_block (i:=j+1) r l)

structure Trace (n h : ℕ) (f : ℕ → ℕ) : Prop where
  rise : Rising n f
  same : ∀ i j, i < j → j < n → f i / 2^h = f j / 2^h

theorem Trace.sub (d : Trace n h f) (z : Rising m x) (q : ∀ i < m, x i < n) :
    Trace m h (fun i => f (x i)) :=
  ⟨fun i j t l => d.rise _ _ (z i j t l) (q _ l),
    fun i j t l => d.same _ _ (z i j t l) (q _ l)⟩

def TwoFans (n k h l : ℕ) (f g : ℕ → ℕ) :=
  ∃ a < n, ∃ b < n,
    Select n k fun i j => Hits h (f a) (f i) (f j) ∧ Hits l (g b) (g i) (g j)

theorem TwoFans.swap (d : TwoFans n k h l f g) : TwoFans n k l h g f := by
  obtain ⟨a,p,b,q,w⟩ := d
  exact ⟨b,q,a,p,w.change fun _ _ _ _ r => r.symm⟩

end
end Voronoi.TwinPaths
