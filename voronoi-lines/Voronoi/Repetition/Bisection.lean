import Voronoi.Repetition.Bands

/-!
# Separating two depths using short lists of cuts
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

/-- At scale k the blocks on the depth axis have length 2^(k+1). -/
def span (k : ℕ) := 2^(k+1)

def row (k t : ℕ) := t / span k

def mid (k r : ℕ) := (2*r+1)*2^k-1

theorem span_pos (k : ℕ) : 0 < span k := by unfold span; positivity

theorem row_alt (k t : ℕ) : row k t = t/2^k/2 := by
  rw [row,span,pow_succ,Nat.div_div_eq_div_mul]

theorem row_bound (k t : ℕ) : row k t ≤ t := Nat.div_le_self _ _

theorem row_low (p : row k t = r) : r * span k ≤ t :=
  p ▸ Nat.div_mul_le_self t (span k)

theorem row_high (p : row k t = r) : t < (r+1) * span k :=
  (Nat.div_lt_iff_lt_mul (span_pos k)).mp (Nat.lt_succ_of_le p.le)

theorem row_left (p : row k t = r) (q : t ≤ mid k r) : t/2^k = 2*r := by
  have x : 0 < (2*r+1)*2^k := by positivity
  have g : t/2^k < 2*r+1 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by unfold mid at q; omega)
  rw [row_alt] at p
  omega

theorem row_right (p : row k t = r) (q : mid k r < t) : t/2^k = 2*r+1 := by
  have g : 2*r+1 ≤ t/2^k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by unfold mid at q; omega)
  rw [row_alt] at p
  omega

theorem bisect_aux (l : s < t) (same : s / 2^n = t / 2^n) :
    ∃ k < n, row k s = row k t ∧ s ≤ mid k (row k s) ∧ mid k (row k t) < t := by
  induction n with
  | zero => simp [l.ne] at same
  | succ n ih =>
    by_cases c : s / 2^n = t / 2^n
    · obtain ⟨k,d,g⟩ := ih c
      exact ⟨k,by omega,g⟩
    change row n s = row n t at same
    have e : s/2^n ≤ t/2^n := Nat.div_le_div_right l.le
    refine ⟨n,by omega,same,?_,?_⟩
    · by_contra! p
      have a := row_right rfl p
      rw [same] at a
      rw [row_alt] at a
      omega
    · by_contra! p
      have a := row_left rfl p
      have r := same
      rw [row_alt,row_alt] at r
      rw [row_alt] at a
      omega

theorem bisect (l : s < t) (p : t ≤ h) :
    ∃ k < bits h, row k s = row k t ∧ s ≤ mid k (row k s) ∧ mid k (row k t) < t := by
  apply bisect_aux l
  have x := p.trans_lt (bits_large h)
  rw [Nat.div_eq_of_lt x,Nat.div_eq_of_lt (l.trans x)]

/-- The extra cut t itself handles identical proposals. -/
def cuts (h t : ℕ) :=
  insert t ((range (bits h)).image fun k => mid k (row k t))

theorem cuts_size (h t : ℕ) : (cuts h t).card ≤ bits h + 1 := by
  unfold cuts
  exact (card_insert_le ..).trans (Nat.add_le_add_right
    (card_image_le.trans_eq (card_range _)) _)

theorem meet_ordered (l : s ≤ t) (p : t ≤ h) :
    ∃ i ∈ cuts h s, i ∈ cuts h t ∧ s ≤ i ∧ i ≤ t := by
  rcases l.eq_or_lt with rfl | r
  · exact ⟨s,mem_insert_self ..,mem_insert_self ..,le_rfl,le_rfl⟩
  obtain ⟨k,d,g,x,y⟩ := bisect r p
  refine ⟨mid k (row k s),mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr d)),?_,x,?_⟩
  · rw [g]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr d))
  · rw [g]; exact y.le

theorem meet_cuts (q : s ≤ h) (p : t ≤ h) :
    ∃ i ∈ cuts h s, i ∈ cuts h t ∧ min s t ≤ i ∧ i ≤ max s t := by
  rcases le_total s t with l | l
  · rw [min_eq_left l,max_eq_right l]
    exact meet_ordered l p
  · obtain ⟨i,u,v,x,y⟩ := meet_ordered l q
    exact ⟨i,v,u,(min_le_right ..).trans x,y.trans (le_max_left ..)⟩

end
end Voronoi.Repetition
