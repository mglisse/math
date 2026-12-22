import Voronoi.Synchrony.Choices
import Voronoi.Endpoint.Chains

/-!
# Recording a list of common cuts and one split per piece
-/

namespace Voronoi.Endpoint.Cuts

open Finset Repetition
open scoped Classical
noncomputable section

variable {a b c d h i j k l m n p q r s t u x y L U : ℕ}
variable {X Y S T : Finset ℕ}

/-- The two endpoints are proposals from the two lists. A split
occurs somewhere in between them. -/
structure Block where
  lo : ℕ
  hit : ℕ
  hi : ℕ
  lower : lo ≤ hit
  upper : hit ≤ hi

theorem Block.le (x : Block) : x.lo ≤ x.hi := x.lower.trans x.upper

def Ordered (f : ℕ → Block) (n : ℕ) :=
  ∀ i j, i < j → j < n → (f i).hi < (f j).lo

def need (k : ℕ) := 3*k

/-- Here, as in the repetition theorem, a cut names the last time on its left. -/
def list (h : ℕ) (X : Finset ℕ) := (Synchrony.choices h X).image (· - 1)

theorem list_size (h : ℕ) (X : Finset ℕ) :
    (list h X).card ≤ X.card*((bits h+1)*6) :=
  card_image_le.trans (Synchrony.choices_size le_rfl _)

def words (h k : ℕ) (X : Finset ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ => list h X)

theorem words_size (h k : ℕ) (X : Finset ℕ) :
    (words h k X).card ≤ X.card^k*((bits h+1)*6)^k := by
  rw [← mul_pow,words,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact Nat.pow_le_pow_left (list_size _ _) k

theorem word (f : ℕ → Block) (v : Ordered f (need k))
    (p : ∀ i < need k, (f i).lo ∈ X ∧ (f i).hi ∈ Y ∧ (f i).hi < 2^h) :
    ∃ w ∈ words h k X, w ∈ words h k Y ∧ ∃ x : Fin k → ℕ,
      (∀ i, x i < need k ∧ (f (x i)).hit ≤ w i) ∧
      ∀ i j, i < j → w i < (f (x j)).hit := by
  let x (i : Fin k) := 3*i.val
  have room (i : Fin k) : x i + 2 < need k := by unfold x need; omega
  have g (i : Fin k) : ∃ t ∈ list h X, t ∈ list h Y ∧
      (f (x i)).hit ≤ t ∧ t < (f (x i+2)).hi := by
    have r := room i
    have q := p (x i+1) (by omega)
    have z := p (x i+2) r
    obtain ⟨t,t₁,t₂,l,u⟩ := Synchrony.four q.1 z.1 q.2.1 z.2.1 (f _).le
      (v _ _ (by omega) r) (f _).le z.2.2
    have a := (f (x i)).upper.trans_lt (v _ (x i+1) (by omega) (by omega))
    exact ⟨t-1,mem_image_of_mem _ t₁,mem_image_of_mem _ t₂,by omega,by omega⟩
  choose w m n y z using g
  refine ⟨w,Fintype.mem_piFinset.mpr m,Fintype.mem_piFinset.mpr n,x,
    fun i => ⟨by have := room i; omega,y i⟩,?_⟩
  intro i j l
  exact (z i).trans ((v _ (x j) (by unfold x; omega) (by have := room j; omega)).trans_le
    (f _).lower)

end
end Voronoi.Endpoint.Cuts
