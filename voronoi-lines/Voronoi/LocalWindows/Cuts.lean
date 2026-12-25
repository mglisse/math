import Voronoi.LocalWindows.Positions

/-!
# A common local word orders the observations on a star
-/

namespace Voronoi.LocalWindows

open Finset Timeline RankWords Endpoint
open scoped Classical
noncomputable section

variable {α β γ ι : Type} [LinearOrder ι]
variable {A : γ → Finset ι} {E : Finset γ} {f : γ → α × α} {P : α → Finset ι}
variable {p q s : Finset ι} {t v : ι}
variable {i j k L b D N M C : ℕ} {z w : Word k} {Q : ℕ → Finset (Word k)}
variable {r u : Fin (k+1) → ι} {x : Fin L → ι}

def Cuts (p : Finset ι) (z : Word k) (r : Fin (k+1) → ι) :=
  ∀ i, position p (r i.castSucc) < z i ∧ z i ≤ position p (r i.succ)

theorem Cuts.strict (l : Cuts p z r) : StrictMono r := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact lt_of_not_ge fun h => (l i).1.not_ge ((l i).2.trans (increasing p h))

theorem Cuts.compare (l : Cuts p z r) (d : Cuts p z u)
    {i j : Fin (k+1)} (t : i < j) : r i < u j := by
  let a : Fin k := ⟨i.val,by omega⟩
  have v : a.succ ≤ j := t
  have h : position p (r i) < position p (u a.succ) :=
    (l a).1.trans_le (d a).2
  exact (lt_of_not_ge fun e => h.not_ge (increasing p e)).trans_le (d.strict.monotone v)

def ranks (p : Finset ι) (x : Fin L → ι) (i : ℕ) :=
  if d : i < L then position p (x ⟨i,d⟩) else 0

theorem ranked (a : Separated s p) (e : StrictMono x) (m : ∀ i, x i ∈ s)
    (l : 1 < L) :
    Agreement.Rising L (ranks p x) ∧ ∀ i < L, ranks p x i < width p := by
  constructor
  · intro i j h t
    rw [ranks,dif_pos (h.trans t),ranks,dif_pos t]
    exact a.increasing (m _) (m _) (e (Fin.mk_lt_mk.mpr h))
  intro i h
  rw [ranks,dif_pos h]
  exact inside _ _ (used a e m l)

end
end Voronoi.LocalWindows
