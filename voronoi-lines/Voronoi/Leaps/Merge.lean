import Voronoi.Leaps.LongPaths

/-!
# Combining edge tests on different subpaths
-/

namespace Voronoi.Leaps

open Finset Exponent Exponent.Count Copies Branches
open scoped Classical
noncomputable section

variable {α β γ ι : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {p q : ι → γ} {w : γ → ℕ} {g : ι → Finset α}
variable {u v : β → ι → γ} {h : β → ι → Finset α} {n D : ℕ}

def fee (b n D : ℕ) := D * (2*b^(b*n+1))

/-- Each observation may select a different subpath for the edge it tests. -/
theorem merge
    (start : ∀ c i, w (p i) ≤ w (u c i)) (stop : ∀ c i, w (v c i) ≤ w (q i))
    (use₀ : ∀ i, ∀ e ∈ two (g i), ∃ c, e ∈ two (h c i))
    (tests : ∀ c, Steps (h c) (u c) (v c) w n D) :
    Steps g p q w (Fintype.card β*n+1) (fee (Fintype.card β) n D) := by
  intro I r hit gap
  let F : α → α → Prop := fun x y => (x,y) ∈ I
  let P := fun c j x y => ∃ e : I, e.val = (x,y) ∧ e.val ∈ two (h c (r j e))
  suffices z : Price id (fun x _ => x) F (fee (Fintype.card β) n D) from
    z I fun _ l => ⟨l,rfl,rfl⟩
  refine Price.steps (m:=n) P (Nat.lt_succ_self _) ?_ ?_
  · intro x y l i
    let e : I := ⟨(x,y),l⟩
    obtain ⟨c,z⟩ := use₀ _ _ (hit i e)
    exact ⟨c,e,rfl,z⟩
  intro c t E s
  let a (e : E) : I := ⟨e.val,(s _ e.property).1.1⟩
  refine tests c E (fun j e => r (t j.castSucc) (a e)) ?_ ?_
  · intro i e
    obtain ⟨b,w,d⟩ := (s _ e.property).1.2 i.castSucc
    have q : b = a e := Subtype.ext w
    subst b
    exact d
  intro i j l e f
  exact (stop c _).trans_lt ((gap _ _ (t.strictMono (Fin.castSucc_lt_castSucc_iff.mpr l))
    (a e) (a f)).trans_le (start c _))

end
end Voronoi.Leaps
