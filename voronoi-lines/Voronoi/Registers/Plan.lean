import Voronoi.Registers.Reveal
import Voronoi.Banded.Compose

/-!
# Counting with a common order and names on the winning contacts
-/

namespace Voronoi.Registers

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline Endpoint ContactOrder
open scoped Classical
noncomputable section

variable {α β ι : Type} {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {z : S.label → S.label → β} {t : Finset S.label → S.label → β}
variable {L C D h b m n q k d : ℕ} {R K : ℝ} {a : Bool} {I : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ} {w : ℕ → Finset S.label → ℕ} {f : ℕ → ℕ}

/-- Assign a name to each winning label at each mark. The name is
recoverable from the label and any one of its partners. -/
def Coherent (S : Sample R3 χ) (z : S.label → S.label → β)
    (t : Finset S.label → S.label → β) :=
  ∀ ⦃i x y⦄, S.Hit i x y → t i x = z x y

theorem Coherent.sub (e : Coherent S z t) (s : I ⊆ S.M) :
    Coherent (S.within I s) z t :=
  fun _ _ _ a => e ⟨s a.mem,a.left,a.right,a.ne⟩

theorem Coherent.keeps (e : Coherent S z t) :
    Keeps (fun x u => t (mark S u) x) z (pairs S) := by
  rintro ⟨x,y⟩ u a k
  have v : S.Hit (mark S u) x y := hit (.inl a)
  cases k
  · exact e v
  exact e v.symm

def Repeats (S : Sample R3 χ) (z : S.label → S.label → β)
    (r : Finset S.label → ℕ) (m C : ℕ) :=
  ∀ E, Many E (contract r (occurrences S.M)) m → Rate z E C

theorem Repeats.sub (u : Repeats S z r m C) (s : I ⊆ S.M) :
    Repeats (S.within I s) z r m C :=
  fun E h => u E (h.weaken fun e _ => image_mono _ (occurrences_sub s e))

open Banded Banded.Plan.Trial Repetition

/-- Only graphs that actually realize the same name at each tested
reference event are charged to the outer order. The bound is uniform
in the type and number of possible names. -/
theorem compose_at (J : ℕ) (χ : Option ℕ) (m : ℕ) (a : Agreement.Bound J f) :
    ∃ l : ℕ → ℕ, Agreement.Bound J l ∧
    ∀ {S : Sample R3 χ} (p : Plan S) {β : Type} {z : S.label → S.label → β}
      {t : Finset S.label → S.label → β},
      Coherent S z t → Repeats S z p.group m (f (levels S.n)) →
      S.M.card ≤ (support S.M).card * l (levels S.n) := by
  obtain ⟨D,u⟩ := Spatial.packing (((ℝ × Data) × ℝ) × ℝ) (8*3+2)
  obtain ⟨n,w⟩ := Spatial.packing ℝ (2+1)
  have rule := OneBand.tests χ J
  obtain ⟨b,K,g,_,o,slow,jobs⟩ := rule (D*2)
  obtain ⟨k,c⟩ := Spatial.packing (((ℝ × Data) × ℝ) × ℝ) (8*(3*(16*K))+2)
  have price : Agreement.Bound J (fun t => cost (D*2) (2*(2*f t)) (g t) n m) :=
    (slow.mul (.const _)).add
      ((((Agreement.Bound.const _).mul ((Agreement.Bound.const _).mul ((Agreement.Bound.const _).mul a))).mul
        (.const _)).mul (.const _))
  refine ⟨_,Recursive.cost D (Grid.required k (b+1+extra m)) price,?_⟩
  intro S p β z t ok rates
  obtain ⟨R,r⟩ := p.unit_exists
  obtain ⟨v,e⟩ := separate (p.place R) (fun x a => t (mark S a) x)
  have big : 1 < 16*K := by linarith only [o]
  have pos : 0 < b+1+extra m := by omega
  have geo : Geometric (point (p.place R) v) (pairs S) (D*2) (b+1+extra m)
      (cost (D*2) (2*(2*f (levels S.n))) (g (levels S.n)) n m) (16*K) := by
    intro H h A y
    obtain ⟨B,_⟩ := p.trials A (fun x hx => erase e ok.keeps pos big (y x hx))
    refine B.divide_graph o r h w ?_ (fun {i} _ _ d => jobs (S:=p.block i) d)
    intro F s many
    have same := fixed e ok.keeps pos big (H:=F) (fun z hz => y z (s hz))
    refine test (fewer h s) same rates ?_
    convert many using 1
    congr 1
    exact Subsingleton.elim _ _
  have rank : Fintype.card S.label ≤ 2^levels S.n := by simpa only [card_univ] using S.rank_size
  have card : Fintype.card (Time S) ≤ 2^levels S.n := by
    rw [Fintype.card_fin]; exact levels_large _
  exact Recursive.paired_of_unique J (by norm_num) u big c (injective v (p.inj r))
    (compare e ok.keeps (p.comp r)) pos geo rank card (supported S) (small S)
    S.small S.M (fun _ m => full m)

theorem compose (χ : Option ℕ) (m : ℕ) (a : Small f) :
    ∃ l : ℕ → ℕ, Small l ∧
    ∀ {S : Sample R3 χ} (p : Plan S) {β : Type} {z : S.label → S.label → β}
      {t : Finset S.label → S.label → β},
      Coherent S z t → Repeats S z p.group m (f (levels S.n)) →
      S.M.card ≤ (support S.M).card * l (levels S.n) := by
  obtain ⟨l,h,v⟩ := compose_at 1 χ m a.iterated
  exact ⟨l,h.small,v⟩

end
end Voronoi.Registers
