import Voronoi.DiameterRows.Scheme

/-!
# Remembering the two contacts and the full offset from the core key
-/

namespace Voronoi.DiameterRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

def span (S : Sample R3 (some d)) (T : Rows S.label Z n) (e : Z) (i : Fin n) :=
  ‖S.Q (T.X i e) (T.l e).1 - S.Q (T.X i e) (T.l e).2‖

def color (A : Scheme d) (S : Sample R3 (some d)) (p : Finset S.label → R3) (T : Rows S.label Z n)
    (e : Z) (i : Fin n) : Color A :=
  (A.code (PoleRows.center S p T e i),A.code (S.Q (T.X i e) (T.l e).1),
    A.code (S.Q (T.X i e) (T.l e).2))

def Fits (A : Scheme d) (S : Sample R3 (some d)) (p : Finset S.label → R3) (T : Rows S.label Z n)
    (e : Z) (i : Fin n) : Tag A → Prop
  | none => Wide S 2 A.M p T e i
  | some (r,c) => PoleRows.Narrow S A.M p T e i ∧ color A S p T e i = c ∧
    if r then span S T e i ≤ 4*A.γ else 4*A.γ ≤ span S T e i

variable (A : Scheme d) (d₀ : PoleRows.Region S A.M p) (com : Breadth.Common S A.c)
    (w : Gaps S.M p T V E L A.K)


theorem supply (S : Sample R3 (some d)) (p : Finset S.label → R3) (T : Rows S.label Z n)
    (e : Z) (i : Fin n) : ∃ t, Fits A S p T e i t := by
  rcases le_total (A.M*Travel.scale S 2 (T.X i e)) (T.rad p e i) with h|h
  · exact ⟨none,h⟩
  rcases le_total (span S T e i) (4*A.γ) with g|g
  · exact ⟨some (true,_),h,rfl,g⟩
  exact ⟨some (false,_),h,rfl,g⟩

theorem Scheme.close {A : Scheme d} {X Y : R3} (v : ‖X‖ ≤ PoleRows.bound A.M)
    (u : ‖Y‖ ≤ PoleRows.bound A.M) (eq : A.code X = A.code Y) : dist X Y < A.ξ/4 :=
  (dist_eq_norm ..).trans_lt (A.mesh _ _ v u eq)

include d₀ w in
theorem feet (m : e ∈ E) (i : Fin n) :
    ‖S.Q (T.X i e) (T.l e).1‖ ≤ PoleRows.bound A.M ∧
    ‖S.Q (T.X i e) (T.l e).2‖ ≤ PoleRows.bound A.M := by
  have v := (seen w.toMarked).outer e m i
  have b : 402 ≤ PoleRows.bound A.M := by linarith only [d₀.big]
  exact ⟨(d₀.box _ (w.next m i) _ v.left).trans b,(d₀.box _ (w.next m i) _ v.right).trans b⟩

end
end Voronoi.DiameterRows
