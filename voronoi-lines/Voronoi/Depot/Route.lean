import Voronoi.Lanes.Paths

/-!
# Access between long-pair observations on a single branch
-/

namespace Voronoi.Depot

open Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}

variable [PartialOrder γ] [LinearOrder τ]
variable {z : Ends I (w ∘ p) e k n D} {t : ι → γ}

def Along (I : Finset ι) (p : ι → γ) (e : ι → α × α) (k : ι → κ) (w : γ → τ) :=
  ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → e i = e j → k i = k j →
    w (p i) ≤ w (p j) → p i ≤ p j

def Crossing (z : Ends I (w ∘ p) e k n D) (i : ι) :=
  w (p (z.start i)) < w (p (z.stop i))

theorem begins (z : Ends I (w ∘ p) e k n D)
    (u : Along I p e k w) (m : i ∈ I) : p (z.start i) ≤ p i :=
  u (z.first m).1 m (z.begin_edge m) (z.begin_key m) (z.first m).2

theorem finishes (z : Ends I (w ∘ p) e k n D)
    (u : Along I p e k w) (m : i ∈ I) : p i ≤ p (z.stop i) :=
  u m (z.last m).1 (z.stop_edge m).symm (z.stop_key m).symm (z.last m).2

theorem across (z : Ends I (w ∘ p) e k n D) (ord : Traversal w)
    (m : i ∈ I) (live : Crossing z i)
    (top : p (z.start i) ≤ q i) (bottom : s i ≤ p (z.stop i)) :
    Send (fun g => z.out (w g)) (p (z.start i)) (q i) (s i) (e i) :=
  ⟨top,z.dir i,fun _ l r => z.live m live _ (ord.mono l) (ord.mono (r.trans bottom))⟩

def tips (z : Ends I (w ∘ p) e k n D) :=
  (I.image z.start ∪ I.image z.stop).image fun i => (e i,p i)

omit [PartialOrder γ] in
theorem tips_size (z : Ends I (w ∘ p) e k n D) : (tips z).card ≤ n+n :=
  card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add z.size z.stop_size))

omit [PartialOrder γ] in
theorem left (z : Ends I (w ∘ p) e k n D) (m : i ∈ I) :
    (e i,p (z.start i)) ∈ tips z :=
  mem_image.mpr ⟨_,mem_union_left _ (mem_image_of_mem z.start m),
    Prod.ext (z.begin_edge m) rfl⟩

omit [PartialOrder γ] in
theorem right (z : Ends I (w ∘ p) e k n D) (m : i ∈ I) :
    (e i,p (z.stop i)) ∈ tips z :=
  mem_image.mpr ⟨_,mem_union_right _ (mem_image_of_mem z.stop m),
    Prod.ext (z.stop_edge m) rfl⟩

theorem along (tree : Tree γ F) (ord : Traversal w)
    (sub : ∀ i ∈ I, p i ≤ r i) (e : ι → α × α) :
    Along I p e (key I e r p) w :=
  fun _ m _ _ t x l => Lanes.path tree ord sub m t x l

theorem comparable (ord : Traversal w) {u v : γ} (l : u ≤ v) (q : w v ≤ w u) :
    u = v :=
  le_antisymm l (ord.between le_rfl q (ord.mono l))

end
end Voronoi.Depot
