import Voronoi.LocalWindows.Cuts

/-!
# An observation before and after each of the chosen cuts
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

/-- Take the first observation, then the end of each selected window. -/
theorem samples (d : 0 < L) (e : StrictMono x)
    (t : Fits L (ranks p x) (ranks q x) z w) :
    ∃ y : Fin (k+1) → Fin L, Cuts p z (x ∘ y) ∧ Cuts q w (x ∘ y) := by
  obtain ⟨l,u,g,h⟩ := t
  let v : Fin k → Fin L := fun i => ⟨u i,(g i).2.1⟩
  let y : Fin (k+1) → Fin L := Fin.cons ⟨0,d⟩ v
  have before (i : Fin k) : (y i.castSucc).val ≤ l i := by
    by_cases h₀ : i.val = 0
    · have r : i.castSucc = 0 := Fin.ext h₀
      simp [r,y]
    let j : Fin k := ⟨i.val-1,by omega⟩
    have r : i.castSucc = j.succ := Fin.ext (by simp [j]; omega)
    rw [r]
    have t : j < i := Fin.mk_lt_mk.mpr (by omega)
    simp only [y,Fin.cons_succ]
    exact (h j i t).le
  have right (i : Fin k) : (y i.succ).val = u i := by simp [y,v]
  have property (i : Fin k) :
      (position p (x (y i.castSucc)) < z i ∧ z i ≤ position p (x (y i.succ))) ∧
      (position q (x (y i.castSucc)) < w i ∧ w i ≤ position q (x (y i.succ))) := by
    obtain ⟨r,s₀,h₁,h₂,h₃,h₄⟩ := g i
    rw [ranks,dif_pos (r.trans s₀)] at h₁ h₃
    rw [ranks,dif_pos s₀] at h₂ h₄
    have d := e.monotone (show y i.castSucc ≤ ⟨l i,r.trans s₀⟩ from before i)
    have t : y i.succ = ⟨u i,s₀⟩ := Fin.ext (right i)
    rw [t]
    exact ⟨⟨(increasing p d).trans_lt h₁,h₂⟩,(increasing q d).trans_lt h₃,h₄⟩
  exact ⟨y,fun i => (property i).1,fun i => (property i).2⟩

end
end Voronoi.LocalWindows
