import Voronoi.SlabWalk.Advance

/-!
# One angular class and one class for each direction
-/

namespace Voronoi.SlabWalk

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression ForwardFeet PlaneCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}

def classAt (A : LocalTilt.Net k η) (T : Table S Z n) (c : ℝ)
    (e : Z) (i : Fin n) : Option (Fin k) → Prop
  | none => LocalTilt.SmallAt T c e i
  | some z => Large T c e i ∧ A.code (T.R e i false) = z

theorem supply (q : Valid T V E L K) (g : Scale c η) (big : 1 ≤ η*K)
    (p : Short T E η) (A : LocalTilt.Net k η) (l : e ∈ E)
    (U : Finset (Fin n)) (high : 1 < U.card) :
    ∃ i ∈ U, ∃ t, classAt A T c e i t := by
  by_contra! h
  have v {i} (m : i ∈ U) : ¬Large T c e i :=
    fun d => h i m (some (A.code (T.R e i false))) ⟨d,rfl⟩
  obtain ⟨i,m,j,t,x⟩ := one_lt_card.mp high
  rcases lt_or_gt_of_ne x with a|a
  · exact h i m none (small_before q g big p l a (v m) (v t))
  exact h j t none (small_before q g big p l a (v t) (v m))

theorem small {A : LocalTilt.Net k η} (t : Fin b ↪o Fin n)
    (h : ∀ e ∈ E, ∀ i, classAt A T c e (t i) none) : SmallFeet (T.pick t) E c :=
  ⟨fun _ m i => (h _ m i).1,fun _ m i => (h _ m i).2⟩

theorem large [Fintype Z] (size : Sized S Z h) (paths : LinearSlice.Paths m)
    (q : Valid T V E L K) (g : Scale c η) (big : 1 ≤ η*K) (p : Short T E η)
    {A : LocalTilt.Net k η} {u : Fin k} (many : required d m h ≤ b)
    (t : Fin b ↪o Fin n) (w : ∀ e ∈ E, ∀ i, classAt A T c e (t i) (some u)) :
    ThinAt V E ((L+1)^2 * PlaneCopies.price d m h) :=
  one size paths (q.pick t) g big (p.pick t) many (fun e l i => (w e l i).1)
    (A:=A) (u:=u) (fun e l i => (w e l i).2)

end
end Voronoi.SlabWalk
