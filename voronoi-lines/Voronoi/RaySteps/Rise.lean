import Voronoi.RaySteps.Shared

/-!
# Skipping a row supplies a large gap at every vertex
-/

namespace Voronoi.RaySteps

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}

theorem Bounds.rise (p : Bounds T V E) (m : e ∈ E) (l : z ∈ E)
    (eq : V a e = V a z) (lt : i.val+1 < j.val) :
    16*S.r (T.X i e) ≤ S.r (T.X j z) := by
  let k : Fin n := ⟨i.val+1,lt.trans j.isLt⟩
  have x := p.cross a _ m _ l eq i k (Nat.lt_succ_self _)
  have y := p.same _ l k j (show k < j from lt)
  linarith only [x,y]

theorem Bounds.jump (p : Bounds T V E) (many : ShortCore.span b 0 ≤ n) :
    ∃ t : Fin b ↪o Fin n, (∀ i, 0 < (t i).val) ∧ OpposedRows.Gaps (T.pick t) V E := by
  obtain ⟨t,a,k⟩ := ShortCore.sample (b:=b) (k:=0)
  refine ⟨t.trans (Fin.castLEOrderEmb many),a,?_⟩
  intro o e m z l eq i j lt
  exact p.rise (i:=Fin.castLE many (t i)) (j:=Fin.castLE many (t j)) m l eq (k lt)

theorem Rays.pick (p : Rays T V E L U w ε) (t : Fin b ↪o Fin n) :
    Rays (T.pick t) V E L U (w ∘ t) ε :=
  ⟨p.toSeen.pick t,p.unit,p.tiny,fun _ _ m _ l eq _ _ lt =>
    p.approx _ _ m _ l eq _ _ (t.strictMono lt)⟩

theorem Rays.short (p : Rays T V E L U w ε) (m : e ∈ E) (h : 0 < i.val) (o : Bool) :
    16*w i e o ≤ S.r (T.X i e) := by
  let z : Fin n := ⟨0,h.trans i.isLt⟩
  have t := p.lens m m (a:=false) rfl (show z < i from h)
  cases o
  · exact (t.short p.tiny).1
  exact (t.short p.tiny).2

end
end Voronoi.RaySteps
