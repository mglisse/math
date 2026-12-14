import Voronoi.Repetition.Bisection

/-!
# Translating the distance test into common cuts
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

variable {H G L R : Finset ℕ} {u : Fin b → ℕ}

/-- An increasing list of cuts with a previous split in each part.
The last cut is included. -/
def Accept (H : Finset ℕ) (u : Fin b → ℕ) :=
  ∀ j, ∃ t ∈ H, t ≤ u j ∧ ∀ i, i < j → u i < t

def Pass (b : ℕ) (H L R : Finset ℕ) :=
  ∃ u : Fin b → ℕ, Accept H u ∧ (∀ j, u j ∈ L) ∧ (∀ j, u j ∈ R)

theorem Pass.mono {L' R' : Finset ℕ} (p : Pass b G L R) (s : G ⊆ H) (l : L ⊆ L')
    (r : R ⊆ R') : Pass b H L' R' := by
  obtain ⟨u,a,x,y⟩ := p
  refine ⟨u,?_,fun i => l (x i),fun i => r (y i)⟩
  intro j
  obtain ⟨t,m,g⟩ := a j
  exact ⟨t,s m,g⟩

theorem Pass.flip (p : Pass b H L R) : Pass b H R L := by
  obtain ⟨u,a,x,y⟩ := p
  exact ⟨u,a,y,x⟩

/-- Look back from depth d in blocks of length q. -/
def windows (h d q : ℕ) :=
  (range (bits h)).image fun k => (d - 2^k)*q+q-1

theorem windows_size (h d q : ℕ) : (windows h d q).card ≤ bits h :=
  card_image_le.trans_eq (card_range _)

def byBlock (H : Finset ℕ) (q : ℕ) := H.image (· / q)

/-- A collection of at least b different backward distance bands is
enough, either on individual levels or on blocks of consecutive levels. -/
theorem pass_windows (s : d ≤ h) (p : 0 < q)
    (wide : b ≤ (bands (byBlock H q) d).card) :
    Pass b H (windows h d q) (windows h d q) := by
  obtain ⟨K,sub,sz⟩ := exists_subset_card_eq wide
  let f := fun i : Fin b => K.orderEmbOfFin sz i.rev
  have pick : ∀ i, ∃ t ∈ H, t/q < d ∧ Nat.log 2 (d-t/q) = f i := by
    intro i
    obtain ⟨t,m,x,y⟩ := mem_bands.mp (sub (K.orderEmbOfFin_mem sz i.rev))
    obtain ⟨t,mt,rfl⟩ := mem_image.mp m
    exact ⟨t,mt,x,y⟩
  let u := fun i => (d - 2^(f i))*q+q-1
  have valid : ∀ i, u i ∈ windows h d q := by
    intro i
    obtain ⟨t,_,_,e⟩ := pick i
    exact mem_image.mpr ⟨f i,mem_range.mpr
      (e ▸ log_lt_bits ((Nat.sub_le d (t/q)).trans s)),rfl⟩
  refine ⟨u,?_,valid,valid⟩
  intro j
  obtain ⟨t,m,l,e⟩ := pick j
  refine ⟨t,m,?_,?_⟩
  · have x := Nat.pow_log_le_self 2 (x:=d-t/q) (by omega)
    rw [e] at x
    exact (Nat.div_le_iff_le_mul p).mp (by omega : t/q ≤ d-2^f j)
  intro i lt
  have r : f j < f i := (K.orderEmbOfFin sz).strictMono (Fin.rev_lt_rev.mpr lt)
  have x := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d-t/q)
  rw [e] at x
  have y := x.trans_le (Nat.pow_le_pow_right (by decide) r)
  obtain ⟨z,_,lz,ez⟩ := pick i
  have a := Nat.pow_log_le_self 2 (x:=d-z/q) (by omega)
  rw [ez] at a
  have e₁ := Nat.sub_add_cancel l.le
  have e₂ := a.trans (Nat.sub_le d (z/q))
  exact lt_of_not_ge fun g => (show d-2^f i < t/q by omega).not_ge
    ((Nat.div_le_iff_le_mul p).mpr g)

theorem pass_bands (s : d ≤ h) (p : b ≤ (bands H d).card) :
    Pass b H (windows h d 1) (windows h d 1) := by
  apply pass_windows s (by decide)
  simpa [byBlock] using p

/-- Enlarge a list so that cuts proposed independently at the two
endpoints can be made equal without leaving the interval between them. -/
def extendCuts (h : ℕ) (L : Finset ℕ) := L.biUnion (cuts h)

theorem extend_size (h : ℕ) (L : Finset ℕ) :
    (extendCuts h L).card ≤ L.card * (bits h+1) := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s:=L) (fun i _ => cuts_size h i)

theorem pass_pairs {x y : Fin b → ℕ}
    (m : ∀ i, x i ∈ H ∧ y i ∈ H)
    (s : ∀ i, x i ≤ h ∧ y i ≤ h)
    (l : ∀ i, x i ∈ L) (r : ∀ i, y i ∈ R)
    (g : ∀ i j, i < j → max (x i) (y i) < min (x j) (y j)) :
    Pass b H (extendCuts h L) (extendCuts h R) := by
  choose u a c using fun i => meet_cuts (s i).1 (s i).2
  refine ⟨u,?_,fun i => mem_biUnion.mpr ⟨_,l i,a i⟩,
    fun i => mem_biUnion.mpr ⟨_,r i,(c i).1⟩⟩
  intro j
  refine ⟨min (x j) (y j),?_,(c j).2.1,fun i ij => (c i).2.2.trans_lt (g _ _ ij)⟩
  rcases le_total (x j) (y j) with e | e
  · rw [min_eq_left e]; exact (m j).1
  · rw [min_eq_right e]; exact (m j).2

theorem pass_subset (z : ∀ t ∈ H, t ≤ h) (u : G ⊆ H) (v : G ⊆ L) (w : G ⊆ R)
    (q : b ≤ G.card) : Pass b H (extendCuts h L) (extendCuts h R) := by
  obtain ⟨K,sub,sz⟩ := exists_subset_card_eq q
  let f := K.orderEmbOfFin sz
  have l : ∀ i, f i ∈ G := fun i => sub (K.orderEmbOfFin_mem sz i)
  apply pass_pairs (x:=f) (y:=f) (fun i => ⟨u (l i),u (l i)⟩)
    (fun i => ⟨z _ (u (l i)),z _ (u (l i))⟩) (fun i => v (l i)) (fun i => w (l i))
  simp

end
end Voronoi.Repetition
