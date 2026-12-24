import Voronoi.Chords.Fast

/-!
# Amplifying the exceptional diameter jumps on a single edge
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

def base (c : ℝ) := c^2/100000000000000

def Escape (S : Sample R3 χ) (F : S.label → S.label → Prop) (W₀ : Table S n) (c : ℝ) :=
  ∀ ⦃x y⦄, F x y → ∀ ⦃t u⦄, t < u →
    c*S.d (W₀ t x y) ≤ 1000000000000*slope S x y*S.d (W₀ u x y)

variable {W₀ : Table S n}

theorem amplify (p : 0 < c) (h : Escape S F W₀ c) (e : F x y) (t u : Fin n)
    (l : t.val + q = u.val) :
    base c^q * S.d (W₀ t x y) ≤ (c*slope S x y/100)^q * S.d (W₀ u x y) := by
  induction q generalizing u with
  | zero =>
    have d : t = u := Fin.ext l
    simp [d]
  | succ q ih =>
    let v : Fin n := ⟨t.val+q,by omega⟩
    have d : v < u := Fin.lt_def.mpr (by unfold v; dsimp; omega)
    have z : base c * S.d (W₀ v x y) ≤ c*slope S x y/100 * S.d (W₀ u x y) := by
      unfold base
      linarith only [mul_le_mul_of_nonneg_left (h e d) p.le]
    have b : 0 < base c := by unfold base; positivity
    rw [pow_succ,pow_succ,mul_comm (base c^q),mul_assoc,mul_assoc]
    have w : 0 ≤ c*slope S x y/100 := by
      unfold slope; positivity
    exact (mul_le_mul_of_nonneg_left (ih v rfl) b.le).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left z (pow_nonneg w q))

def skip (n : ℕ) (i : Fin n) : Fin (10*n) := ⟨10*i.val,by omega⟩

theorem jump_gaps {W₀ : Table S (10*n)} (p : 0 < c) (k : 1 ≤ R) (b : margin K ≤ R*base c^8)
    (run : Run S F W₀ c δ R) (h : Escape S F W₀ c) (e : F x y) :
    Gaps S F (pass W₀ (skip n)) (request (c*slope S x y/100) K) := by
  intro i j l m first last t u lt
  have g : (skip n t).val+10 ≤ (skip n u).val := by
    unfold skip; dsimp; omega
  let v : Fin (10*n) := ⟨(skip n t).val+1,by omega⟩
  let w : Fin (10*n) := ⟨(skip n t).val+9,by omega⟩
  have a : skip n t < v := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have f : w < skip n u := Fin.lt_def.mpr (by unfold w; dsimp; omega)
  have z := amplify p h e v w (q:=8) rfl
  have l₀ := run.grow first e a
  have m₀ := (le_mul_of_one_le_left (run.mixed e w).pd.le k).trans (run.grow e last f)
  have ps := (run.mixed e v).ps
  have pa : 0 < c*slope S x y/100 := by positivity
  unfold request pass
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos pa 8)]
  simp only [Function.comp_apply]
  linarith only [z,mul_le_mul_of_nonneg_right b (run.mixed first (skip n t)).pd.le,
    mul_le_mul_of_nonneg_left l₀ (by positivity : 0 ≤ base c^8),
    mul_le_mul_of_nonneg_left m₀ (pow_pos pa 8).le]

theorem escapes (V : Motion χ) (P : Angles χ) (q : ℕ) {W₀ : Table S (10*fastRows V P)}
    (p : 0 < c) (sc : c ≤ 1) (k : 1 ≤ R) (b : margin (P.atQ 0).K ≤ R*base c^8)
    (run : Run S F W₀ c (P.atQ 0).δ R) (h : Escape S F W₀ c) :
    Sparse univ F q (fastFee V P (levels S.n)) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => used ⟨x,y,g⟩
  obtain ⟨x,y,m⟩ := used
  have ne : (univ : Finset (Edges S F)).Nonempty := ⟨⟨(x,y),m⟩,mem_univ _⟩
  obtain ⟨e,_,l⟩ := exists_min_image _
    (fun e : Edges S F => slope S e.val.1 e.val.2) ne
  have n : 0 < 10*fastRows V P := by unfold fastRows; positivity
  have ps := (run.mixed e.property ⟨0,n⟩).ps
  have cap := (run.mixed e.property ⟨0,n⟩).turn
  have f : StrictMono (skip (fastRows V P)) := by
    intro i j lt
    exact Fin.lt_def.mpr (by unfold skip; dsimp; omega)
  have z := (run.take (fun _ _ g => g) f).resize (jump_gaps p k b run h e.property)
  refine fast V P q (by positivity) ?_ sc (by linarith only [(P.atQ 0).large]) z ?_
  · linarith only [mul_le_mul_of_nonneg_left cap p.le,p]
  intro a d g
  linarith only [mul_le_mul_of_nonneg_left (l ⟨(a,d),g⟩ (mem_univ _)) p.le]

end
end Voronoi.Chords
