import Voronoi.Agreement.Size

/-!
# Alternating choices from separated blocks

Each entry can be a pair of different proposals. Only the order
between different entries is required.
-/

namespace Voronoi.Agreement

open Finset Repetition Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l m n p q r s t h M : ℕ} {A B : Finset ℕ}

theorem between {u v : ℕ} (a : ℕ → ℕ) (b : ℕ → ℕ)
    (w : ∀ i j, i < j → j < length r → max (a i) (b i) < min (a j) (b j))
    (p : ∀ i < length r, a i ∈ A ∧ b i ∈ B ∧ u ≤ min (a i) (b i) ∧ max (a i) (b i) ≤ v)
    (h : v ≤ M) :
    ∃ k ∈ cuts r M A, k ∈ cuts r M B ∧ u ≤ k ∧ k ≤ v := by
  let f (i : ℕ) := if i % 2 = 0 then a i else b i
  have l (i) : min (a i) (b i) ≤ f i := by unfold f; split <;> simp
  have t (i) : f i ≤ max (a i) (b i) := by unfold f; split <;> simp
  have z : Rising (length r) f :=
    fun i j o q => (t i).trans_lt ((w _ _ o q).trans_le (l j))
  have g : Alternate (length r) A B f := by
    intro i q
    unfold f
    split
    · exact (p _ q).1
    exact (p _ q).2.1
  obtain ⟨k,x,y,i,e,j,d,lo,hi⟩ :=
    agree z (fun i a => ((t i).trans (p i a).2.2.2).trans h) g
  exact ⟨k,x,y,(p _ e).2.2.1.trans ((l i).trans lo),hi.trans ((t j).trans (p _ d).2.2.2)⟩

def need (r k : ℕ) := (length r + 1) * k

def start (r : ℕ) (i : Fin k) := (length r + 1) * i.val

theorem following (r : ℕ) {i j : Fin k} (h : i < j) : start r i + length r < start r j := by
  have a := Nat.mul_le_mul_left (length r+1) (show i.val+1 ≤ j.val from h)
  rw [Nat.mul_add,mul_one] at a
  unfold start; omega

theorem last (r : ℕ) (i : Fin k) : start r i + length r < need r k := by
  have a := Nat.mul_le_mul_left (length r+1) (show i.val+1 ≤ k from i.isLt)
  rw [Nat.mul_add,mul_one] at a
  unfold start need; omega

def words (r M k : ℕ) (A : Finset ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ => cuts r M A)

theorem words_size (r M k : ℕ) (A : Finset ℕ) :
    (words r M k A).card ≤ A.card^(power r*k)*(cost r M)^k := by
  rw [words,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (size _ _ _) _

theorem block (r k : ℕ) (a b : ℕ → ℕ)
    (z : ∀ i j, i < j → j < need r k → b i < a j)
    (p : ∀ i < need r k, a i ∈ A ∧ b i ∈ B ∧ a i ≤ b i ∧ b i ≤ M) :
    ∃ w ∈ words r M k A, w ∈ words r M k B ∧
      ∀ i : Fin k, b (start r i) < w i ∧ w i ≤ b (start r i + length r) := by
  have g (i : Fin k) : ∃ t ∈ cuts r M A, t ∈ cuts r M B ∧ b (start r i) + 1 ≤ t ∧
      t ≤ b (start r i + length r) := by
    have e := last r i
    let x := fun j => start r i + (j + 1)
    have h (j) (y : j < length r) : x j < need r k := by unfold x; omega
    apply between (r:=r) (fun j => a (x j)) (fun j => b (x j)) _ _ (p _ e).2.2.2
    · intro u v l m
      rw [max_eq_right (p _ (h u (by omega))).2.2.1,min_eq_left (p _ (h v m)).2.2.1]
      exact z _ _ (by unfold x; omega) (h _ m)
    intro j l
    have d := p _ (h j l)
    rw [min_eq_left d.2.2.1,max_eq_right d.2.2.1]
    refine ⟨d.1,d.2.1,z _ _ (by unfold x; omega) (h _ l),?_⟩
    rcases (show x j ≤ start r i + length r by unfold x; omega).eq_or_lt with q|q
    · rw [q]
    exact (z _ _ q e).le.trans (p _ e).2.2.1
  choose w x y b using g
  exact ⟨w,Fintype.mem_piFinset.mpr x,Fintype.mem_piFinset.mpr y,b⟩

end
end Voronoi.Agreement
