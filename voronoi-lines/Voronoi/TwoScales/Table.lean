import Voronoi.TwoScales.Rings

/-!
# One graph, with separated rows of observations
-/

namespace Voronoi.TwoScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n} {L₀ : Finset S.label → S.label → S.label → ℝ} {e : Bool}

structure Table (S : Sample R3 χ) (O : R3) (F : S.label → S.label → Prop)
    (L₀ : Finset S.label → S.label → S.label → ℝ) (W₀ : Chords.Table S n)
    (C R : ℝ) (d : Annuli n (ratio C R)) : Prop where
  large : 1 ≤ C
  pr : 1 ≤ R
  see : ∀ ⦃x y⦄, F x y → ∀ t,
    Seen S O (d.lo t) (d.hi t) C (L₀ (W₀ t x y) x y) (W₀ t x y) x y

def tag (S : Sample R3 χ) (O : R3) (L₀ : Finset S.label → S.label → S.label → ℝ)
    (W₀ : Chords.Table S n) (k : Option Bool) (t : Fin n) (x y : S.label) :=
  match k with
  | none => ∀ z, z = x ∨ z = y → ¬Small S O (L₀ (W₀ t x y) x y) (W₀ t x y) z
  | some e => Small S O (L₀ (W₀ t x y) x y) (W₀ t x y) (head e x y)

theorem cover (S : Sample R3 χ) (O : R3) (L₀ : Finset S.label → S.label → S.label → ℝ)
    (W₀ : Chords.Table S n) (t : Fin n) (x y : S.label) :
    ∃ k, tag S O L₀ W₀ k t x y := by
  by_cases h : Small S O (L₀ (W₀ t x y) x y) (W₀ t x y) x
  · exact ⟨some true,h⟩
  by_cases l : Small S O (L₀ (W₀ t x y) x y) (W₀ t x y) y
  · exact ⟨some false,l⟩
  exact ⟨none,by rintro _ (rfl|rfl); exact h; exact l⟩

namespace Table

variable {d : Annuli n (ratio C R)} (p : Table S O F L₀ W₀ C R d)
include p

theorem gaps {i j : Fin n} (lt : i < j) : 100*(4*C*d.hi i) < d.lo j/400 := by
  have g := d.gaps lt
  have pos := mul_pos (one_pos.trans_le p.large) (d.hi_pos i)
  unfold ratio at g
  linarith only [g,mul_le_mul_of_nonneg_right p.pr pos.le,pos]

theorem move (V : Motion χ) (need : V.need ≤ q) (f : Fin q ↪o Fin n)
    (sub : ∀ ⦃x y⦄, G x y → F x y)
    (test : ∀ ⦃x y⦄, G x y → ∀ t, tag S O L₀ W₀ none (f t) x y) :
    Price π₀ name G (density (V.price q (levels S.n))) := by
  let T := S.inUnits O one_pos
  refine Price.sparse (V.cover (S:=T) (F:=G) (levels S.n)
    (a:=fun t => d.lo (f t)/400) (z:=fun t => 4*C*d.hi (f t)) need
    (fun t => (div_pos (d.lo_pos _) (by norm_num)).le) ?_
    (fun _ _ l => p.gaps (f.strictMono l)) ?_) S.rank_size
  · intro t
    linarith only [d.lo_pos (f t),d.valid (f t),
      mul_le_mul_of_nonneg_right p.large (d.hi_pos (f t)).le]
  intro x y g t
  have u := p.see (sub g) (f t)
  exact ⟨_,⟨u.hit.mem,u.hit.left,u.hit.right,u.hit.ne⟩,u.band p.large (d.hi_pos _).le (test g t)⟩

theorem pin (f : Fin q ↪o Fin n) (sub : ∀ ⦃x y⦄, G x y → F x y)
    (test : ∀ ⦃x y⦄, G x y → ∀ t, tag S O L₀ W₀ (some e) (f t) x y) :
    Pinned S O G L₀ (Chords.pass W₀ f) R e := by
  refine ⟨fun _ _ h t => (p.see (sub h) (f t)).hit,test,
    fun _ _ h t => (p.see (sub h) (f t)).near (e:=e) (test h t),?_⟩
  intro x y u v h g t s l
  have z := p.see (sub h) (f t)
  have w := (p.see (sub g) (f s)).low (e:=e) (test g s)
  have k := d.gaps (f.strictMono l)
  unfold ratio at k
  unfold Chords.pass
  simp only [Function.comp_apply]
  have r := one_pos.trans_le p.pr
  linarith only [k,w,mul_le_mul_of_nonneg_left z.fits r.le,mul_pos r z.pos]

end Table

end
end Voronoi.TwoScales
