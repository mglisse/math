import Voronoi.Current.Axes

/-!
# Test only the required initial segment
-/

namespace Voronoi.Current

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {d n m k h J b : ℕ} {f g x : ℕ → ℕ} {χ : Option ℕ}

structure Profile (μ : Basis) (V : ℕ → Short.Motion χ) : Prop where
  need : Rate μ 0 (fun h => (V h).need)
  price : ∀ b : ℕ → ℕ, Rate μ (extra μ+1) (fun h => (V h).price (b h) h)

abbrev Regular := @Profile χ .exponential

theorem Profile.cap {V : ℕ → Short.Motion χ} (v : Profile μ V) (b : ℕ → ℕ) :
    Rate μ 2 (fun h => (V h).price (b h) h) :=
  (v.price b).lift (by cases μ <;> decide)

/-- The input may include many more intervals than the test needs. The
price of this version of the test ignores all the extra intervals. -/
def initial (V : Short.Motion χ) : Short.Motion χ where
  need := V.need
  price _ := V.price V.need
  slow _ := V.slow _
  cover := by
    intro q S F b L R many pos cap sep w
    let u : Fin V.need ↪o Fin b := Fin.castLEOrderEmb many
    exact V.cover q (a:=L ∘ u) (z:=R ∘ u) le_rfl (fun i => pos (u i))
      (fun i => cap (u i)) (fun _ _ lt => sep (u.strictMono lt)) (fun _ _ m i => w m (u i))

theorem regular {V : ℕ → Short.Motion χ}
    (a : Rate μ 0 (fun h => (V h).need))
    (p : Rate μ (extra μ+1) (fun h => (V h).price (V h).need h)) :
    Profile μ (fun h => initial (V h)) := ⟨a, fun _ => p⟩

end
end Voronoi.Current
