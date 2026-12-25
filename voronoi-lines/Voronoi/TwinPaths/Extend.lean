import Voronoi.TwinPaths.Pieces

/-!
# A piece must reach every exterior point in at least one tree
-/

namespace Voronoi.TwinPaths

open Finset Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q H K M N : ℕ}
variable {f g x y : ℕ → ℕ} {R S : ℕ → ℕ → Prop}
open Repetition (row span row_low row_high)

def Reaches (m n : ℕ) (f g : ℕ → ℕ) :=
  ∀ ⦃a j⦄, a+m+1 < n → j < n → (j < a ∨ a+m+1 < j) →
    Touch (f a) (f (a+m+1)) (f j) ∨ Touch (g a) (g (a+m+1)) (g j)

theorem Reaches.swap (p : Reaches m n f g) : Reaches m n g f :=
  fun _ _ u v h => (p u v h).symm

theorem reach (z : Step m k) (x : Trace n h f) (y : Trace n l g)
    (miss : ¬TwoFans n (k+1) h l f g) : Reaches m n f g := by
  intro a j w u outside
  by_contra! h
  obtain ⟨p,q⟩ := h
  obtain ⟨r,t,d⟩ := interior w
  obtain ⟨i,ui,s,us,v⟩ := z (x.sub r t) (y.sub r t)
  apply miss
  refine ⟨inside a i,t _ ui,inside a s,t _ us,?_⟩
  rcases outside with left|right
  · exact Select.extend (R:=fun c e => Hits _ (f (inside a i)) (f c) (f e) ∧
        Hits _ (g (inside a s)) (g c) (g e)) v r t left (by omega)
        ⟨x.before w ui left p,y.before w us left q⟩ (Or.inl fun i l => (d i l).1)
  exact Select.extend (R:=fun c e => Hits _ (f (inside a i)) (f c) (f e) ∧
      Hits _ (g (inside a s)) (g c) (g e)) v r t right u
      ⟨x.after w ui right u p,y.after w us right u q⟩ (Or.inr fun i l => (d i l).2)

end
end Voronoi.TwinPaths
