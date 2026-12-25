import Voronoi.LocalRings.Witnesses

/-!
# Ordered annuli for all edges at once
-/

namespace Voronoi.LocalRings

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space LocalGrid Exponent.Count
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

variable {Z β : Type} [Fintype Z] {V : Bool → Z → β} {e : Z → Name α ι}
variable {G₀ : ℝ} {Y : Z → ℕ → ℕ} {u v : Z}

open Grid (required enough)

omit [Fintype α] in
theorem layers (k : 1 ≤ K) (cmp : Comparable p A K) (o : 1 ≤ G₀)
    (pack : Packing E (8*(K*G₀)+2) D)
    (ord : Earlier V Y (required D b)) (full : ∀ z i, i < required D b → g.mark A (e z) (Y z i)) :
    ∃ R : Z → Annuli b G₀, Ordered V R ∧ ∀ z, Witnessed p A (R z) (e z) := by
  let a z i := 4*g.rad (Y z i)
  let d z (j : Fin b) := G₀*(4*g.rad (cap V Y z (j.val*enough D)))
  have good (z : Z) (j : Fin b) : d z j ≤ a z ((j.val+1)*enough D) := by
    obtain ⟨_,_,u⟩ := hit k cmp o pack ord full z j
    exact (u false).1.trans (u false).2
  have move (t : Bool) (z w : Z) (l : V t z = V t w) (i) (j : Fin b) (h : i ≤ j.val*enough D) :
      G₀*a z i ≤ d w j :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (g.grow (across ord l h (start D j))) (by norm_num)) (by linarith)
  have a0 z i : 0 < a z i := mul_pos (by norm_num) (g.pos _)
  let R (z : Z) : Annuli b G₀ :=
    ⟨a z 0,d z,fun j => a z ((j.val+1)*enough D),a0 _ _,fun _ =>
      mul_pos (by linarith) (mul_pos (by norm_num) (g.pos _)),good z,
      fun j => move false z z rfl 0 j (Nat.zero_le _),
      fun _ j ij => move false z z rfl _ j (Nat.mul_le_mul_right _ ij)⟩
  refine ⟨R,⟨fun t z w l j => move t z w l 0 j (Nat.zero_le _),
    fun t z w l _ j ij => move t z w l _ j (Nat.mul_le_mul_right _ ij)⟩,fun z => ?_⟩
  obtain ⟨_,i,h,_,_,y,_⟩ := full z 0 (Nat.succ_pos _)
  exact ⟨⟨i,h,g.close y⟩,hit k cmp o pack ord full z⟩

theorem size (i : Fin n) (x : Fin n → Z → ℕ)
    (m : ∀ i z, g.mark A (e z) (x i z))
    (y : ∀ i, Function.Injective (fun z => (e z,x i z))) :
    Fintype.card Z ≤ slots α ι := by
  choose t u v w a h using fun z => (m i z).2
  refine Fintype.card_le_of_injective (fun z => (e z,t z,v z)) ?_
  intro z l e'
  obtain ⟨p,q⟩ := Prod.mk.inj e'
  obtain ⟨q,r⟩ := Prod.mk.inj q
  apply y i
  exact Prod.ext p (show x i z = x i l by rw [← h z,← h l,p,q,r])

theorem Geometric.test (k : 1 ≤ K) (cmp : Comparable p A K) (o : 1 ≤ G₀)
    (pack : Packing E (8*(K*G₀)+2) D) (a : Geometric p A L b C G₀) (g : Grid p) :
    Test g A L (required D b) C := by
  intro Z β _ e V x c m y h
  let Y (z : Z) (i : ℕ) := if l : i < required D b then x ⟨i,l⟩ z else 0
  have full (z : Z) (i) (l : i < required D b) : g.mark A (e z) (Y z i) := by
    rw [show Y z i = x ⟨i,l⟩ z from dif_pos l]
    exact m _ _
  have early : Earlier V Y (required D b) := by
    intro t z w s i j l r
    unfold Y
    rw [dif_pos (l.trans r),dif_pos r]
    exact h t _ _ (Fin.mk_lt_mk.mpr l) z w s
  obtain ⟨R,u,v⟩ := layers k cmp o pack early full
  exact a _ _ e V R (size ⟨0,Nat.succ_pos _⟩ x m y) c u v

end
end Voronoi.LocalRings
