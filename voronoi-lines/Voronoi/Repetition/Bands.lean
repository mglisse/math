import Voronoi.Repetition.Tree

/-!
# Few previous distance bands force short lists of depths
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

variable {H G : Finset ℕ}

/-- The binary length, allowing also the argument zero. -/
def bits (h : ℕ) := Nat.log 2 h + 1

theorem bits_pos (h : ℕ) : 0 < bits h := Nat.succ_pos _

theorem log_lt_bits (p : i ≤ h) : Nat.log 2 i < bits h :=
  Nat.lt_succ_of_le (Nat.log_mono_right p)

theorem bits_large (h : ℕ) : h < 2^bits h := Nat.lt_pow_succ_log_self (by decide) _

/-- Earlier entries seen from t, grouped by the size of the distance back. -/
def bands (H : Finset ℕ) (t : ℕ) :=
  (H.filter (· < t)).image (fun i => Nat.log 2 (t-i))

theorem mem_bands : i ∈ bands H t ↔ ∃ j ∈ H, j < t ∧ Nat.log 2 (t-j) = i := by
  simp [bands,and_assoc]

theorem bands_sub (p : G ⊆ H) (t : ℕ) : bands G t ⊆ bands H t :=
  image_mono _ (filter_subset_filter _ p)

theorem same_band (p : m < s) (q : s < t)
    (u : Nat.log 2 (s-m) = k) (v : Nat.log 2 (t-m) = k) :
    Nat.log 2 (t-s) < k := by
  have x := Nat.pow_log_le_self 2 (x:=s-m) (by omega)
  have y := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t-m)
  rw [u] at x
  rw [v,pow_succ] at y
  exact Nat.log_lt_of_lt_pow (by omega) (by omega)

/-- Each group seen from the first point loses a band when we recurse.
The point itself will still be counted. -/
theorem few_bands (size : ∀ t ∈ H, t ≤ h) (few : ∀ t ∈ H, (bands H t).card < b) :
    H.card ≤ (bits h + 1)^b := by
  induction b generalizing H with
  | zero =>
    have e : H = ∅ := eq_empty_iff_forall_notMem.mpr fun t m =>
      Nat.not_lt_zero _ (few t m)
    simp [e]
  | succ b ih =>
    rcases H.eq_empty_or_nonempty with e | ne
    · simp [e]
    let m := H.min' ne
    have hm : m ∈ H := min'_mem H ne
    let f := fun t => Nat.log 2 (t-m)
    have low : ∀ t ∈ H.erase m, m < t := by
      intro t ht
      obtain ⟨a,z⟩ := mem_erase.mp ht
      exact lt_of_le_of_ne (min'_le H _ z) (Ne.symm a)
    have sub : Set.MapsTo f (↑(H.erase m) : Set ℕ) (↑(range (bits h)) : Set ℕ) := fun t x =>
      mem_range.mpr (log_lt_bits ((Nat.sub_le ..).trans (size _ (mem_of_mem_erase x))))
    have bound : ∀ k ∈ range (bits h), ((H.erase m).filter (f · = k)).card ≤
        (bits h + 1)^b := by
      intro k _
      let G := (H.erase m).filter (f · = k)
      have s : G ⊆ H := (filter_subset _ _).trans (erase_subset ..)
      apply ih (H:=G) (fun t p => size t (s p))
      intro t p
      obtain ⟨ht,ft⟩ := mem_filter.mp p
      have g : k ∈ bands H t := mem_bands.mpr ⟨m,hm,low t ht,ft⟩
      have a : bands G t ⊆ (bands H t).erase k := by
        intro j r
        refine mem_erase.mpr ⟨?_,bands_sub s _ r⟩
        obtain ⟨u,hu,q,rfl⟩ := mem_bands.mp r
        obtain ⟨hx,fx⟩ := mem_filter.mp hu
        exact (same_band (low u hx) q fx ft).ne
      have c := card_le_card a
      rw [card_erase_of_mem g] at c
      have l := few t (s p)
      have z := card_pos.mpr (show (bands H t).Nonempty from ⟨k,g⟩)
      omega
    have a := sum_le_sum bound
    rw [← card_eq_sum_card_fiberwise sub,sum_const,card_range,smul_eq_mul] at a
    rw [card_erase_of_mem hm] at a
    have z : 0 < (bits h + 1)^b := by positivity
    rw [pow_succ,mul_add,mul_one,mul_comm _ (bits h)]
    omega

def stale (b : ℕ) (H : Finset ℕ) := H.filter (fun t => (bands H t).card < b)

theorem stale_size (b : ℕ) (size : ∀ t ∈ H, t ≤ h) :
    (stale b H).card ≤ (bits h+1)^b := by
  apply few_bands (fun t p => size t (mem_filter.mp p).1)
  exact fun t p => lt_of_le_of_lt (card_le_card (bands_sub (filter_subset _ _) _))
    (mem_filter.mp p).2

end
end Voronoi.Repetition
