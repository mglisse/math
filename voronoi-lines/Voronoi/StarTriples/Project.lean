import Voronoi.StarTriples.Patterns

/-!
# A linear bound if each three-edge path has a shifted angular chart
-/

namespace Voronoi.StarTriples

open Finset Endpoint Log Log.Cut Log.Cut.Overlap Compression
open scoped Classical
noncomputable section

variable {Z α β ι : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b : ℕ} {a : Bool} {e x y z : Z} {j : β}
variable {P Q : ι → Z → Z → Prop} {U W : Finset ι}

open Exponent Exponent.Count Exponent.Nearest AngularScale Ribbon
variable {d q : ℕ} {S : Sample R3 (some d)} {r s : Fin (S.k+2)} {l : Z → S.label × S.label}
open ShiftAngles Exposure
open LocalFrames (need)
variable {C : Z → Finset S.label} {X : Fin n → Z → Finset S.label}
variable {t : Fin b ↪o Fin n} {B : S.label → Site R3} {p : Polar.Parameters R3 q}
variable {Y : Layout S} {w : S.label → Bool}

def atEdge (S : Sample R3 (some d)) (l : Z → S.label × S.label)
    (C : Z → Finset S.label) (X : Fin n → Z → Finset S.label)
    (B : S.label → Site R3) (i : Fin n) (v : Z) (j : S.label) :=
  (B j).station (S.X (X i v)-S.Q (C v) (l v).1)

def rows (l : Z → S.label × S.label) (X : Fin n → Z → Finset S.label)
    (H : Finset Z) (t : Fin b ↪o Fin n) : Rows S (form l H) b :=
  fun i v => X (t i) (back l H v)

theorem read (v : Edges S (form l H)) (j : S.label) (i : Fin b) :
    (B j).station (readAt S (C ∘ back l H) (rows l X H t) i v) =
      atEdge S l C X B (t i) (back l H v) j := by
  unfold atEdge
  rw [pair v]
  rfl

theorem project (g : Bounded V l E L) (h : Path V l E e x z)
    (m : Readings l (atEdge S l C X B) e x z t) :
    ShiftAngles.Orders S (C ∘ back l (tri e x z)) (rows l X (tri e x z) t)
      B (l x).1 (l e).1 (l e).2 (l z).2 := by
  obtain ⟨a,c,f,k⟩ := h.labels g
  refine ⟨⟨e,mem.mpr (.inl rfl),rfl⟩,
    ⟨x,mem.mpr (.inr (.inl rfl)),Prod.ext rfl a⟩,
    ⟨z,mem.mpr (.inr (.inr rfl)),Prod.ext c rfl⟩,f,k,?_,?_,?_⟩
  · intro i v
    rw [read,read,← pair v]
    exact m.forward i _ (mark v)
  · intro i
    obtain ⟨r,u,le⟩ := m.earlier i
    obtain ⟨v,rfl⟩ := restore (h.injective g) u
    exact ⟨v,by rw [read,read]; exact le⟩
  intro i
  obtain ⟨r,u,le⟩ := m.later i
  obtain ⟨v,rfl⟩ := restore (h.injective g) u
  exact ⟨v,by rw [read,read]; exact le⟩

theorem angular (g : Bounded V l E L) (ne : r ≠ s)
    (colors : ∀ v ∈ E, S.color (l v).1 = r ∧ S.color (l v).2 = s)
    (res : Respects Y p)
    (up : ∀ i v, v ∈ E → atEdge S l C X (chooseDir Y.1 w) i v (l v).1 ≤
      atEdge S l C X (chooseDir Y.1 w) i v (l v).2)
    (many : 4*(need p d+1) ≤ n)
    (test : ∀ ⦃e x z⦄, Path V l E e x z → ∀ t : Fin (need p d+1) ↪o Fin n,
      ShiftAngles.Test S p (C ∘ back l (tri e x z)) (rows l X (tri e x z) t) w (l e).1 (l e).2) :
    ThinAt V E (cost n L) := by
  refine readings g up many ?_
  intro e x z h t m
  exact res (test h t) (size _ _ _ _ _) (roles h.sub ne colors) (project g h m)

end
end Voronoi.StarTriples
