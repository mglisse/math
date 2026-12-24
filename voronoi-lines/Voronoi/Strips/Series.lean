import Voronoi.Strips.Choice

/-!
# A common series of annuli from linearly many rows
-/

namespace Voronoi.Strips

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K H R : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

/-- Lock together any columns sharing an anchor. Different groups can
use different rows, always in the same interval of radii. -/
theorem series [Fintype γ] [Nonempty γ] [Nonempty β]
    (ord : Branches.Traversal w) (o : Ordered w a)
    (h : 1 ≤ H) (k : 1 ≤ K) (pack : Packing (E × ℝ) (H*K+2) D)
    (cap : steps D b ≤ m) (Z : β → E) (keep : β → γ → Prop)
    (used : ∀ u, ∃ v, keep u v)
    (locality : ∀ i u v, keep u v → dist (a i v).center (Z u) ≤ H*(a i v).radius) :
    ∃ (d : Annuli b K) (i : Fin m) (P : Node f), P.radius ≤ d.core ∧ (∀ v, P < a i v) ∧
      ∃ r : Fin b → β → Fin m, ∀ j u v, keep u v →
        (a (r j u) v).radius ∈ Set.Icc (d.lo j) (d.hi j) := by
  obtain ⟨B,p,o₁,c,l,g⟩ := peaks a cap
  let z := Classical.arbitrary β
  obtain ⟨v,u⟩ := used z
  obtain ⟨i,P,p₀,q⟩ := first ord o h k pack (fun i => locality i z v u) (c 0) (l 0)
  choose r mem low using fun j : Fin b => fun x => choice ord o h k pack
    (keep:=keep x) (fun i v => locality i x v) (c j.succ) (g j)
  have hits (j : Fin b) (x y) (e : keep x y) :
      (a (r j x) y).radius ∈ Set.Icc (K*f.scale (p j.castSucc)) (f.scale (p j.succ)) :=
    ⟨low j x y e,l _ _ (mem j x) y⟩
  have pos := zero_lt_one.trans_le k
  refine ⟨⟨f.scale (p 0),fun j => K*f.scale (p j.castSucc),fun j => f.scale (p j.succ),
    f.pos _,fun _ => mul_pos pos (f.pos _),fun j => (hits j z v u).1.trans (hits j z v u).2,
    ?_,?_⟩,i,P,p₀,q,r,hits⟩
  · intro j
    exact mul_le_mul_of_nonneg_left (f.strict.monotone (o₁ (Fin.zero_le _))) pos.le
  intro j j' e
  exact mul_le_mul_of_nonneg_left (f.strict.monotone (o₁
    (show j.succ ≤ j'.castSucc from e))) pos.le

end
end Voronoi.Strips
