import Voronoi.Timeline.Estimate
import Voronoi.Rate.Growth

/-!
# Dependence of the repetition estimate on the reciprocal exponent
-/

namespace Voronoi

open Rate Timeline

theorem Rate.Poly.comp {f g : ℕ → ℕ} (a : Poly f) (b : Poly g) :
    Poly (fun q => f (g q)) := by
  obtain ⟨k,w⟩ := a
  exact ((b.add (Poly.const 2)).pow k).mono fun q => w (g q)

theorem Rate.Expo.comp {f g : ℕ → ℕ} (a : Expo f) (b : Poly g) :
    Expo (fun q => f (g q)) := by
  obtain ⟨f,p,t⟩ := a
  exact ⟨_,p.comp b,fun q => t (g q)⟩

theorem Timeline.factor_expo (b : ℕ) : Expo (factor b) := by
  induction b with
  | zero => exact Expo.const 2
  | succ b ih =>
    have k := (Poly.const 2).mul Poly.var
    have d := ((Expo.const 3).mul (ih.comp (k.mul k))).pow k
    exact ((Expo.const 2).mul d).mul ((Expo.const 2).pow ((Poly.const 2).mul k))

end Voronoi
