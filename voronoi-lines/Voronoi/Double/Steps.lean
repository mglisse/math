import Voronoi.Sight.Total

/-!
# Using the first path estimate without names
-/

namespace Voronoi.Double

open Origins Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition
variable [Fintype α]
variable [PartialOrder γ] [LinearOrder τ]
variable {C : ι → ι → Prop} {A : Bool → ι → γ} {z : ι → γ}

/-- The gap is between the bottoms of all requests in one
step and the tops of all requests in a later step. -/
def Separated (I : Finset ι) (x y : ι → τ) (e : ι → α × α) (m D : ℕ) :=
  ∀ (E : Finset (α × α)) (r : Fin m → E → ι),
    (∀ j a, r j a ∈ I) → (∀ j (a : E), e (r j a) = a.val) →
    (∀ i j, i < j → ∀ u v, y (r i u) < x (r j v)) → Cheap E D

variable {x y : ι → τ}

theorem Separated.sub (u : Separated I x y e m D) (s : J ⊆ I) :
    Separated J x y e m D :=
  fun E r l => u E r fun j a => s (l j a)

/-- Keeping alternate observations makes the gaps on individual
edges sufficient. The intermediate observation on the later edge
is already beyond all the earlier ones. -/
theorem Separated.test (u : Separated I x y e m D) :
    Lanes.Test I x y e k (2*m+2) D := by
  intro E r mem same _ order gap
  let f (i : Fin m) : Fin (2*m+2) := ⟨2*i.val,by omega⟩
  let g (i : Fin m) : Fin (2*m+2) := ⟨2*i.val+1,by omega⟩
  apply u E (fun j => r (f j)) (fun _ _ => mem _ _) (fun _ _ => same _ _)
  intro i j h a b
  have v : f i < g i := Nat.lt_succ_self _
  have w : g i < f j := by change 2*i.val+1 < 2*j.val; omega
  exact (order _ _ v a b).trans (gap _ _ w b)

def Start (I : Finset ι) (p d : ι → γ) (e : ι → α × α) (w w' : γ → τ) (h F N : ℕ) :=
  ∃ m D, Lanes.toll (2*m+2) h F ≤ N ∧ load (2*m+2) h D ≤ N ∧
    Separated I (w ∘ p) (w ∘ d) e m D ∧ Separated I (w' ∘ p) (w' ∘ d) e m D

omit [PartialOrder γ] in
theorem Start.sub (u : Start I p d e w w' h F N) (s : J ⊆ I) : Start J p d e w w' h F N := by
  obtain ⟨m,D,a,b,l,r⟩ := u
  exact ⟨m,D,a,b,l.sub s,r.sub s⟩

def ticket (m F h D : ℕ) := Lanes.toll (2*m+2) h F + load (2*m+2) h D

theorem ticket_small (m F : ℕ) {u : ℕ → ℕ} (a : Repetition.Small u) :
    Repetition.Small (fun h => ticket m F h (u h)) :=
  (Lanes.toll_small _ _).add (load_small _ a)

omit [PartialOrder γ] in
theorem start (l : Separated I (w ∘ p) (w ∘ d) e m D)
    (r : Separated I (w' ∘ p) (w' ∘ d) e m D) (s : ticket m F h D ≤ N) :
    Start I p d e w w' h F N :=
  ⟨m,D,(Nat.le_add_right ..).trans s,(Nat.le_add_left ..).trans s,l,r⟩

variable [Fintype γ] [Nonempty γ]

theorem Start.get (u : Start I p d e w w' h F N) (tree : Tree γ F) (ord : Walks w w')
    (sz : I.card ≤ 2^h) (low : ∀ i ∈ I, p i ≤ d i) (cost : (I.image e).card ≤ K) :
    Nonempty (File I p d e w w' (K*N) N) := by
  obtain ⟨m,D,b,d,l,r⟩ := u
  have t := (units_constant I e ()).trans cost
  obtain ⟨z⟩ := file tree ord sz (by omega : 2 ≤ 2*m+2) low t
    (single_run ..) (single_run ..) l.test r.test
  exact ⟨{ z with size := z.size.trans (Nat.mul_le_mul_left _ b)
                  left := fun t x => (z.left t x).trans d
                  right := fun t x => (z.right t x).trans d }⟩

end
end Voronoi.Double
