import Voronoi.Repetition.Dyadic
import Voronoi.Repetition.Bills

/-!
# Event charges on whole blocks of depths
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

variable {V : Finset ι}

/-- Project an event branching to the top of its depth block. -/
def top (k : ℕ) (w : List Bool) := up w (row k w.length * span k)

def flags (T U : Finset ι) (h k : ℕ) :=
  ((tree h []).filter (Fork T U 1)).image (top k)

theorem flags_count (p : U ⊆ T) (h k : ℕ) : (flags T U h k).card ≤ U.card :=
  card_image_le.trans (branching p h)

theorem flags_mem (u : z.length ≤ h) (g : Fork T U 1 (up z t)) (l : t < z.length)
    (d : row k t = r) : up z (r*span k) ∈ flags T U h k := by
  refine mem_image.mpr ⟨up z t,mem_filter.mpr ⟨mem_root.mpr (by rw [up_level l.le]; omega),g⟩,?_⟩
  rw [top,up_level l.le,d,← up_coherent (up_le z t) (by rw [up_level l.le]; exact row_low d)]

def blockList (T U : Finset ι) (h k : ℕ) (v : List Bool) :=
  if v ∈ flags T U h k then windows h (row k v.length) (span k) else ∅

theorem block_budget (q : 0 < b) (p : U ⊆ T) (h k : ℕ) :
    ∑ v ∈ tree h [], (blockList T U h k v).card^b ≤ (bits h)^b * U.card := by
  let G := flags T U h k
  calc
    _ ≤ ∑ v ∈ tree h [], if v ∈ G then bits h^b else 0 := by
      refine sum_le_sum fun v _ => ?_
      dsimp only [G,blockList]
      split
      · exact Nat.pow_le_pow_left (windows_size ..) _
      · simp [zero_pow q.ne']
    _ ≤ _ := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      apply Nat.mul_le_mul_left
      refine le_trans (card_le_card ?_) (flags_count p h k)
      exact fun _ u => (mem_filter.mp u).2

def admitted (T S U V : Finset ι) (b h k : ℕ) (v : List Bool) :=
  Pass b (history T S 1 v) (blockList T U h k v) (blockList T V h k v)

theorem admitted_total (lim : Limit E A b D) (q : 0 < b) (p : Valid P T) (h k : ℕ) :
    ∑ e ∈ E, tally h [] (admitted T (A e) (P e.1) (P e.2) b h k) ≤
      2^b*D * (bits h^b * weight P) :=
  total_bill (T:=T) lim (fun v x => blockList T (P x) h k v)
    (fun e => admitted T (A e) (P e.1) (P e.2) b h k)
    (fun _ _ _ _ m => m) (fun x => block_budget q (p x) h k)

theorem row_between (a : row k i = r) (c : row k j = r) (l : i ≤ t) (m : t ≤ j) :
    row k t = r := by
  have x : row k i ≤ row k t := Nat.div_le_div_right l
  have y : row k t ≤ row k j := Nat.div_le_div_right m
  omega

theorem row_round (k r : ℕ) : row k (r*span k) = r :=
  Nat.mul_div_cancel _ (span_pos _)

end
end Voronoi.Repetition
