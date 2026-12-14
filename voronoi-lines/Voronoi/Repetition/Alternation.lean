import Voronoi.Repetition.Pass

/-!
# Alternating choices along one depth path
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

variable {H G L R L' R' : Finset ℕ}

/-- The two kinds of step alternate, starting on the left. -/
def Alternating (L R : Finset ℕ) (n : ℕ) :=
  ∃ f : ℕ → ℕ, (∀ i j, i < j → j < n → f i < f j) ∧
    ∀ i < n, f i ∈ if i % 2 = 0 then L else R

theorem Alternating.mono (a : Alternating L R n) (l : L ⊆ L') (r : R ⊆ R') :
    Alternating L' R' n := by
  obtain ⟨f,s,m⟩ := a
  refine ⟨f,s,?_⟩
  intro i lt
  have g := m i lt
  split_ifs at g ⊢
  · exact l g
  · exact r g

theorem Alternating.grow (a : Alternating L R n)
    (l : ∀ i ∈ L, i < t) (r : ∀ i ∈ R, i < t)
    (p : t ∈ if n % 2 = 0 then L' else R') (x : L ⊆ L') (y : R ⊆ R') :
    Alternating L' R' (n+1) := by
  obtain ⟨f,s,m⟩ := a
  refine ⟨fun i => if i < n then f i else t,?_,?_⟩
  · intro i j ij e
    dsimp only
    rw [if_pos (show i < n by omega)]
    split
    · exact s i j ij (by omega)
    have g := m i (by omega)
    split at g
    · exact l _ g
    · exact r _ g
  · intro i g
    dsimp only
    rcases (show i ≤ n by omega).eq_or_lt with rfl | l
    · simpa only [lt_self_iff_false,↓reduceIte] using p
    rw [if_pos l]
    have z := m i l
    split_ifs at z ⊢
    · exact x z
    · exact y z

/-- Longest such sequence, truncated at the first 2b entries. -/
def lengths (b : ℕ) (L R : Finset ℕ) := (range (2*b+1)).filter (Alternating L R)

theorem lengths_nonempty (b : ℕ) (L R : Finset ℕ) : (lengths b L R).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),funZero⟩⟩
where
  funZero : Alternating L R 0 := ⟨fun _ => 0,fun _ _ _ l => by omega,fun _ l => by omega⟩

def turns (b : ℕ) (L R : Finset ℕ) := (lengths b L R).max' (lengths_nonempty ..)

theorem turns_spec (b : ℕ) (L R : Finset ℕ) :
    turns b L R ≤ 2*b ∧ Alternating L R (turns b L R) := by
  obtain ⟨l,r⟩ := mem_filter.mp (max'_mem (lengths b L R) (lengths_nonempty ..))
  exact ⟨Nat.le_of_lt_succ (mem_range.mp l),r⟩

theorem turns_ge (a : Alternating L R n) (p : n ≤ 2*b) : n ≤ turns b L R :=
  le_max' (lengths b L R) n (mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩)

theorem turns_mono (b : ℕ) (p : L ⊆ L') (q : R ⊆ R') :
    turns b L R ≤ turns b L' R' :=
  turns_ge ((turns_spec b L R).2.mono p q) (turns_spec b L R).1

theorem turns_step (g : turns b L R < 2*b)
    (l : ∀ i ∈ L, i < t) (r : ∀ i ∈ R, i < t)
    (p : t ∈ if turns b L R % 2 = 0 then L' else R') (x : L ⊆ L') (y : R ⊆ R') :
    turns b L R < turns b L' R' :=
  turns_ge ((turns_spec b L R).2.grow l r p x y) g

theorem pass_alternating (a : Alternating L R (2*b)) (z : ∀ t ∈ H, t ≤ h)
    (u : L ⊆ H) (v : R ⊆ H) (l : L ⊆ L') (r : R ⊆ R') :
    Pass b H (extendCuts h L') (extendCuts h R') := by
  obtain ⟨f,s,m⟩ := a
  have x : ∀ i : Fin b, f (2*i.val) ∈ L := by
    intro i
    simpa using m (2*i.val) (by omega)
  have y : ∀ i : Fin b, f (2*i.val+1) ∈ R := by
    intro i
    have q := m (2*i.val+1) (by omega)
    rwa [if_neg (by omega)] at q
  apply pass_pairs (x:=fun i => f (2*i.val)) (y:=fun i => f (2*i.val+1))
    (fun i => ⟨u (x i),v (y i)⟩) (fun i => ⟨z _ (u (x i)),z _ (v (y i))⟩)
    (fun i => l (x i)) (fun i => r (y i))
  intro i j e
  exact max_lt (lt_min (s _ _ (by omega) (by omega)) (s _ _ (by omega) (by omega)))
    (lt_min (s _ _ (by omega) (by omega)) (s _ _ (by omega) (by omega)))

end
end Voronoi.Repetition
