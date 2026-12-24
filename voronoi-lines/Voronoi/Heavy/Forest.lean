import Voronoi.Repetition.Count

/-!
# Heavy paths in a finite forest with arbitrary branching
-/

namespace Voronoi.Heavy

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α γ κ : Type} [Fintype α] [Fintype γ] [PartialOrder γ]
variable {v w s t : γ} {A : Finset γ} {x y : α} {e : α × α}
variable {E G : γ → Finset (α × α)} {V : γ → Finset α}
variable {U : Finset κ} {p : κ → α × α} {L : κ → Finset γ}
variable {b h D : ℕ}

/-- The order runs from a root towards the leaves. -/
def Forest (γ : Type) [PartialOrder γ] : Prop :=
  ∀ ⦃v w s : γ⦄, v ≤ s → w ≤ s → v ≤ w ∨ w ≤ v

def below (s : γ) := univ.filter (fun v => s ≤ v)

theorem mem_below : v ∈ below s ↔ s ≤ v := by simp [below]

theorem below_pos (v : γ) : 0 < (below v).card :=
  card_pos.mpr ⟨v,mem_below.mpr le_rfl⟩

theorem below_mono (l : v ≤ w) : below w ⊆ below v :=
  fun _ h => mem_below.mpr (l.trans (mem_below.mp h))

theorem below_lt (l : v < w) : (below w).card < (below v).card :=
  card_lt_card ((ssubset_iff_of_subset (below_mono l.le)).mpr
    ⟨v,mem_below.mpr le_rfl,fun x => l.not_ge (mem_below.mp x)⟩)

def rank (v : γ) := Nat.log 2 (below v).card

theorem rank_mono (l : v ≤ w) : rank w ≤ rank v :=
  Nat.log_mono_right (card_le_card (below_mono l))

theorem rank_high (v : γ) : rank v ≤ Nat.log 2 (Fintype.card γ) :=
  Nat.log_mono_right (card_le_univ _)

def depth (v : γ) := Nat.log 2 (Fintype.card γ) - rank v

theorem depth_mono : Monotone (depth (γ:=γ)) :=
  fun _ _ g => Nat.sub_le_sub_left (rank_mono g) _

theorem depth_eq : depth v = depth w ↔ rank v = rank w := by
  have x := rank_high v
  have y := rank_high w
  unfold depth
  omega

theorem depth_high (size : Fintype.card γ ≤ 2^h) (v : γ) : depth v ≤ h := by
  apply (Nat.sub_le ..).trans
  exact (Nat.log_mono_right size).trans_eq (Nat.log_pow (by decide : 1 < 2) h)

/-- Descendants of one vertex at its own rank form a chain. -/
theorem Forest.fork (τ : Forest γ) (a : s ≤ v) (c : s ≤ w)
    (av : rank v = rank s) (cw : rank w = rank s) : v ≤ w ∨ w ≤ v := by
  by_contra fail
  have d : Disjoint (below v) (below w) := disjoint_left.mpr fun _ l r =>
    fail (τ (mem_below.mp l) (mem_below.mp r))
  have g := card_le_card (union_subset (below_mono a) (below_mono c))
  rw [card_union_of_disjoint d] at g
  have x : 2^rank v ≤ (below v).card := Nat.pow_log_le_self _ (below_pos _).ne'
  have y : 2^rank w ≤ (below w).card := Nat.pow_log_le_self _ (below_pos _).ne'
  have z : (below s).card < 2^(rank s + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at z
  rw [av] at x
  rw [cw] at y
  omega

def SameTop (s v : γ) :=
  s ≤ v ∧ rank s = rank v ∧ ∀ t, t ≤ v → rank t = rank v → s ≤ t

theorem Forest.top_exists (τ : Forest γ) (v : γ) : ∃ s, SameTop s v := by
  let A := univ.filter (fun s => s ≤ v ∧ rank s = rank v)
  have ne : A.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,le_rfl,rfl⟩⟩
  obtain ⟨s,a,b⟩ := exists_minimal ne
  obtain ⟨l,m⟩ := (mem_filter.mp a).2
  exact ⟨s,l,m,fun t h e => (τ l h).elim id (b (mem_filter.mpr ⟨mem_univ _,h,e⟩))⟩

def Forest.top (τ : Forest γ) (v : γ) := (τ.top_exists v).choose

theorem Forest.head (τ : Forest γ) (v : γ) : SameTop (τ.top v) v :=
  (τ.top_exists v).choose_spec

theorem Forest.same (τ : Forest γ) (l : v ≤ w) (g : depth v = depth w) :
    τ.top v = τ.top w := by
  have x := τ.head v
  have y := τ.head w
  have r := depth_eq.mp g
  exact le_antisymm (x.2.2 _ (y.2.2 _ l r) (y.2.1.trans r.symm))
    (y.2.2 _ (x.1.trans l) (x.2.1.trans r))

def Forest.path (τ : Forest γ) (s : γ) := univ.filter fun v => τ.top v = s

theorem Forest.chain (τ : Forest γ) (a : v ∈ τ.path s) (c : w ∈ τ.path s) :
    v ≤ w ∨ w ≤ v := by
  have x := τ.head v
  have y := τ.head w
  rw [(mem_filter.mp a).2] at x
  rw [(mem_filter.mp c).2] at y
  exact τ.fork x.1 y.1 x.2.1.symm y.2.1.symm

end
end Voronoi.Heavy
