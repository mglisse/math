import Voronoi.OppositeRays.Steps
import Voronoi.OutwardRows.Estimate

/-!
# Opposite motions measured from either contact of any earlier neighbor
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

def side (U : R3) (a : Bool) := if a then -U else U

theorem side_flip (U : R3) (a : Bool) : side U (!a) = -side U a := by
  cases a <;> simp [side]

theorem side_unit (d : ‖U‖ = 1) (a : Bool) : ‖side U a‖ = 1 := by
  cases a <;> simp [side,d]

def normalAt (T : Table S Z n) (i : Fin n) (e : Z) := normal S (T.X i e) (T.l e).1

structure Rays (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (U : R3) (w : Fin n → Z → Bool → ℝ) (ε : ℝ) : Prop extends Seen T V E L where
  unit : ‖U‖ = 1
  tiny : 10^6*ε ≤ 1
  approx : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → ∀ o b, Approx (side U b) (contact T j z b-contact T i e o) (w j z b) ε

def Diameters (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z)
    (w : Fin n → Z → Bool → ℝ) (ε : ℝ) :=
  ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z →
    ∀ i j, i < j → ∀ b, S.d (T.X i e) ≤ ε*w j z b

theorem Rays.visit (p : Rays T V E L U w ε) (m : e ∈ E) (i : Fin n) (a : Bool) :
    S.Hit (T.X i e) (T.label e a) (T.label e (!a)) := by
  cases a
  · exact p.outer _ m i
  exact (p.outer _ m i).symm

theorem Rays.lens (p : Rays T V E L U w ε) (m : e ∈ E) (l : z ∈ E)
    (eq : V a e = V a z) (lt : i < j) :
    Sight S (T.X i e) (T.X j z) (T.label z a) (T.label z (!a))
      (side U a) (w j z a) (w j z (!a)) ε := by
  have name : T.label z a = T.label e a := p.copies.fixed a l m eq.symm
  have h := p.visit l j a
  refine ⟨(p.outer _ m i).mem,name.symm ▸ (p.visit m i a).left,h.mem,h.left,h.right,
    side_unit p.unit a,?_,?_⟩
  · rw [name]
    have v := p.approx _ _ m _ l eq _ _ lt a a
    unfold contact at v
    rwa [name] at v
  rw [← side_flip,show S.Q (T.X i e) (T.label z a) = contact T i e a by rw [name]; rfl]
  exact p.approx _ _ m _ l eq _ _ lt a (!a)

theorem Rays.sweep (p : Rays T V E L U w ε) (d₀ : Diameters T V E w ε)
    (m : e ∈ E) (l : z ∈ E) (eq : V a e = V a z) (lt : i < j) :
    Sweep S (T.X i e) (T.X j z) (T.label z a) (T.label z (!a))
      (side U a) (w j z a) (w j z (!a)) ε :=
  ⟨p.lens m l eq lt,d₀ _ _ m _ l eq _ _ lt _,d₀ _ _ m _ l eq _ _ lt _⟩

def chordSize (T : Table S Z n) (i : Fin n) (e : Z) :=
  ‖contact T i e true-contact T i e false‖

/-- Subtraction eliminates the later contact, leaving a bound on
the earlier chord regardless of all the other winners. -/
theorem Rays.small (p : Rays T V E L U w ε) (a) (e) (m : e ∈ E) (z) (l : z ∈ E)
    (eq : V a e = V a z) (i j) (lt : i < j) (b) :
    chordSize T i e ≤ 2*ε*w j z b := by
  let R := w j z b • side U b
  have v := norm_sub_le_norm_sub_add_norm_sub (contact T j z b-contact T i e false)
    R (contact T j z b-contact T i e true)
  rw [sub_sub_sub_cancel_left,norm_sub_rev R] at v
  unfold chordSize
  unfold R at v
  linarith only [v,(p.approx a e m z l eq i j lt false b).near,
    (p.approx a e m z l eq i j lt true b).near]

end
end Voronoi.RaySteps
