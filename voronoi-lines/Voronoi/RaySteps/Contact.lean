import Voronoi.RaySteps.Frame

/-!
# The far contact also starts below the center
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

theorem Rays.chord (p : Rays T V E L U w ε) (m : e ∈ E) (h : 0 < i.val) (o : Bool) :
    4*‖contact T i e o-contact T i e false‖ ≤ S.r (T.X i e) := by
  let z : Fin n := ⟨0,h.trans i.isLt⟩
  have a (b) := p.approx false e m e m rfl z i (show z < i from h) false b
  have s (b) : 8*‖contact T i e b-contact T z e false‖ ≤ S.r (T.X i e) := by
    have d := (a b).size (side_unit p.unit b) (by linarith only [p.tiny])
    linarith only [p.short m h b,d]
  have t := norm_sub_le_norm_sub_add_norm_sub (contact T i e o)
    (contact T z e false) (contact T i e false)
  rw [norm_sub_rev (contact T z e false)] at t
  linarith only [t,s o,s false]

theorem Rays.start (p : Rays T V E L U w ε) (m : e ∈ E) (h : 0 < i.val) (o : Bool)
    (q : High T E f.N) :
    inner ℝ (contact T i e o) f.N ≤ inner ℝ (S.X (T.X i e)) f.N := by
  have a := p.outer _ m i
  have u := (OutwardRows.normal_height (f:=f) a.mem a.left (q e m i)).1
  have t := real_inner_le_norm (contact T i e o-contact T i e false) f.N
  rw [inner_sub_left,f.normN,mul_one] at t
  change inner ℝ (contact T i e false) f.N + _ ≤ _ at u
  linarith only [u,t,p.chord m h o]

theorem upper (p : Seen T V E L) (m : e ∈ E) (i : Fin n) (o : Bool) (f : Frame R3) :
    inner ℝ (S.X (T.X i e)) f.N ≤ inner ℝ (contact T i e o) f.N + S.r (T.X i e) := by
  have a := p.outer _ m i
  have b : T.label e o ∈ T.X i e := by cases o; exact a.left; exact a.right
  have z := real_inner_le_norm (normal S (T.X i e) (T.label e o)) f.N
  rw [f.normN,norm_normal a.mem b,one_mul] at z
  rw [center a.mem (T.label e o),inner_add_left,real_inner_smul_left]
  exact add_le_add le_rfl (mul_le_of_le_one_right (S.positive_r _ a.mem).le z)

end
end Voronoi.RaySteps
