import Voronoi.Heavy.Path

/-!
# Charging an edge with many well-separated returns along the ancestor chain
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

/-- Record the ranks visited by the edge on the way to v. -/
def past (E : γ → Finset (α × α)) (v : γ) (e : α × α) :=
  (univ.filter fun w => w ≤ v ∧ e ∈ E w).image depth

omit [Fintype α] in
theorem mem_past {i : ℕ} : i ∈ past E v e ↔ ∃ w ≤ v, e ∈ E w ∧ depth w = i := by
  simp [past,and_assoc]

def rest (E : γ → Finset (α × α)) (b : ℕ) (v : γ) :=
  (E v).filter fun e => (bands (past E v e) (depth v)).card < b

def group (E : γ → Finset (α × α)) (v : γ) (u : Fin b → ℕ) :=
  (E v).filter fun e => Accept (past E v e) u

/-- All edge histories passing the same cuts admit a common sequence
of disjoint parts, even if they visit different vertices. -/
theorem Forest.group_cheap (τ : Forest γ) (k : Test E b D) (v : γ) (u : Fin b → ℕ) :
    Cheap (group E v u) D := by
  let F := group E v u
  have pick (i : Fin b) (e : F) :
      ∃ w ≤ v, e.val ∈ E w ∧ depth w ≤ u i ∧ ∀ j, j < i → u j < depth w := by
    obtain ⟨t,m,l,g⟩ := (mem_filter.mp e.property).2 i
    obtain ⟨w,a,x,rfl⟩ := mem_past.mp m
    exact ⟨w,a,x,l,g⟩
  choose r a using pick
  apply k F r (fun i e => (a i e).2.1) (fun i e f => τ (a i e).1 (a i f).1)
  intro i j ij e f
  have z := (a i e).2.2.1.trans_lt ((a j f).2.2.2 i ij)
  have miss := fun l => z.not_ge (depth_mono l)
  exact lt_of_le_not_ge ((τ (a i e).1 (a j f).1).resolve_right miss) miss

theorem group_size (p : Ends E V) {u : Fin b → ℕ} (a : Cheap (group E v u) D) :
    (group E v u).card ≤ D * (V v).card := by
  have z := a (fun x => if x ∈ V v then 1 else 0)
  rw [← card_filter] at z
  have id : (univ.filter (fun x => x ∈ V v)) = V v := by ext; simp
  rw [id] at z
  apply le_trans _ z
  calc
    _ = ∑ _e ∈ group E v u, 1 := by simp
    _ ≤ _ := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨l,r⟩ := p _ _ (mem_filter.mp he).1
      simp only [if_pos l,if_pos r,le_refl,min_self]

theorem Forest.at_node (τ : Forest γ) (k : Test E b D) (p : Ends E V)
    (size : Fintype.card γ ≤ 2^h) (v : γ) :
    (E v).card ≤ (rest E b v).card + bits h ^ b * D * (V v).card := by
  let W := words b (windows h (depth v) 1)
  have sub : E v ⊆ rest E b v ∪ W.biUnion (group E v) := by
    intro e m
    apply mem_union.mpr
    by_cases f : (bands (past E v e) (depth v)).card < b
    · exact .inl (mem_filter.mpr ⟨m,f⟩)
    obtain ⟨u,a,l,_⟩ := pass_bands (depth_high size v) (not_lt.mp f)
    exact .inr (mem_biUnion.mpr ⟨u,mem_words.mpr l,mem_filter.mpr ⟨m,a⟩⟩)
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_biUnion_le.trans ?_) _))
  have c := sum_le_sum (s:=W) (fun u _ => group_size p (τ.group_cheap k v u))
  dsimp only [W] at c
  rw [sum_const,smul_eq_mul,words_size,← mul_assoc] at c
  exact c.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (windows_size ..) _)))

end
end Voronoi.Heavy
