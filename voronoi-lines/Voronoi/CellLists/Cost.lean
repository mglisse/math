import Voronoi.CellLists.File

/-!
# A uniform price for every subfamily of the paths
-/

namespace Voronoi.CellLists

open Finset Timeline Tickets Branches Runs
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {x y : ι → τ} {w w' : γ → τ}
variable {b n C D K L h m N F : ℕ}

open Tier

def fee (C D F : ℕ) := size C F + CellLists.load D

theorem price {f g : ℕ → ℕ} (a : Rate .height 1 f) (b : Rate .height 1 g) (F : ℕ) :
    Rate .height 1 (fun h => fee (f h) (g h) F) := by
  have t := (Rate.const 2).mul (((Rate.const 16).mul (a.add (.const 1))).add (.const 1))
  have s := (t.mul (.const 4)).mul (.const (2*(F+1)))
  exact s.add ((Rate.const 8).mul (((Rate.const 4).mul b).add (.const 4)))

variable [PartialOrder γ] [LinearOrder τ]

theorem larger (f : Lanes.File I p q e w w' (K*size C F) (CellLists.load D))
    (z : fee C D F ≤ N) : Nonempty (Lanes.File I p q e w w' (K*N) N) :=
  have u := (Nat.le_add_right ..).trans z
  have v := (Nat.le_add_left ..).trans z
  ⟨{ f with size := f.size.trans (Nat.mul_le_mul_left _ u)
            left := fun t x => (f.left t x).trans v
            right := fun t x => (f.right t x).trans v }⟩

def Provides (I : Finset ι) (p q : ι → γ) (e : ι → α × α) (w w' : γ → τ) (N : ℕ) :=
  ∀ ⦃J⦄, J ⊆ I → ∀ ⦃K⦄, (J.image e).card ≤ K →
    Nonempty (Lanes.File J p q e w w' (K*N) N)

theorem Provides.sub (a : Provides I p q e w w' N) (s : J ⊆ I) :
    Provides J p q e w w' N :=
  fun _ m => a (m.trans s)

theorem supply [Fintype γ] [Nonempty γ] [Fintype α] (tree : Tree γ F) (ord : Walks w w')
    (low : ∀ i ∈ I, p i ≤ q i) (z : fee C D F ≤ N)
    (l : Ready I (w ∘ p) (w ∘ q) e (fun _ => ()) C D)
    (r : Ready I (w' ∘ p) (w' ∘ q) e (fun _ => ()) C D) :
    Provides I p q e w w' N := by
  intro J s K b
  obtain ⟨x⟩ := single tree ord (fun _ m => low _ (s m)) b (l.sub s) (r.sub s)
  exact larger x z

end
end Voronoi.CellLists
