import Voronoi.Guides.Charge

/-!
# Translating the selected observations to the ordered repetition theorem
-/

namespace Voronoi.Guides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

variable {p q : ↥S.M → Node f} {T : Finset ℕ} {a₁ a₂ : ℕ} {c : ℝ} {Y : R3}
variable {time : ↥S.M → ℕ} {a₀ b₀ : S.label → Finset ℕ}
    {e : S.label × S.label} {I : Finset (S.label × S.label)}

def reads (B : Finset ↥S.M) (x y : ↥S.M → S.label) (time : ↥S.M → ℕ)
    (e : S.label × S.label) :=
  (B.filter fun i => edge x y i = e).image time

theorem mem_reads : a₁ ∈ reads B x y time e ↔
    ∃ i ∈ B, edge x y i = e ∧ time i = a₁ := by
  simp only [reads,mem_image,mem_filter,and_assoc]

theorem mass (one : ∀ i ∈ B, ∀ k ∈ B, edge x y k = edge x y i → time i = time k → i = k) :
    Timeline.mass (B.image (edge x y)) (reads B x y time) = B.card := by
  have g := card_eq_sum_card_fiberwise (s:=B) (f:=edge x y) (t:=B.image (edge x y))
    fun _ e => mem_image_of_mem _ e
  unfold Timeline.mass
  rw [g]
  apply sum_congr rfl
  intro e _
  refine card_image_iff.mpr ?_
  intro i hi k hk d
  obtain ⟨a,p⟩ := mem_filter.mp hi
  obtain ⟨c,q⟩ := mem_filter.mp hk
  exact one _ a _ c (q.trans p.symm) d

theorem available :
    Timeline.Inside I (reads B x y time) (B.image time) := by
  intro e _ t h
  obtain ⟨i,m,_,rfl⟩ := mem_reads.mp h
  exact mem_image_of_mem _ m

theorem charged (d : Separates B x y time a₀) (h : Separates B y x time b₀) :
    Timeline.Charged I (reads B x y time) (fun u => a₀ u ∪ b₀ u) := by
  have one (u v : ↥S.M → S.label) (a : S.label → Finset ℕ) (coord : S.label × S.label → S.label)
      (z₀ : ∀ i, coord (edge x y i) = u i)
      (e₀ : ∀ i k, edge x y k = edge x y i → edge u v k = edge u v i)
      (p : Separates B u v time a) (l : ∀ t, a t ⊆ a₀ t ∪ b₀ t) (e) :
      Timeline.Separated (reads B x y time e) (a₀ (coord e) ∪ b₀ (coord e)) := by
    intro s₁ h₁ s₂ h₂ lt
    obtain ⟨i,hi,rfl,rfl⟩ := mem_reads.mp h₁
    obtain ⟨k,hk,h',rfl⟩ := mem_reads.mp h₂
    have q₀ := (p _ hi _ hk (e₀ _ _ h') (fun d => lt.ne (congrArg _ d))).sub (l _)
    rw [divides,min_eq_left lt.le,max_eq_right lt.le] at q₀
    rw [z₀]
    exact q₀
  intro e _
  refine ⟨one x y _ Prod.fst (fun _ => rfl) (fun _ _ => id) d (fun _ => subset_union_left) e,
    one y x _ Prod.snd (fun _ => rfl) ?_ h (fun _ => subset_union_right) e⟩
  exact fun _ _ e => congrArg Prod.swap e

/-- All edges occur in each row. Observations in consecutive rows are strictly ordered. -/
def Test (B : Finset ↥S.M) (x y : ↥S.M → S.label) (time : ↥S.M → ℕ) (m h : ℕ) :=
  ∀ (I : Finset (S.label × S.label)) (a : Fin m → I → ↥S.M),
    (∀ i e, a i e ∈ B) → (∀ i (e : I), edge x y (a i e) = e.val) →
    (∀ i j, i < j → ∀ e f, time (a i e) < time (a j f)) → Timeline.Cheap I h

theorem limit (g : Test B x y time m h) : Timeline.Limit I (reads B x y time) m h := by
  rintro F _ ⟨z,l,v⟩
  choose a u d t using fun i e => mem_reads.mp (l i e)
  exact g F a u d (fun i j h e f => by rw [t,t]; exact v _ _ h e f)

end
end Voronoi.Guides
