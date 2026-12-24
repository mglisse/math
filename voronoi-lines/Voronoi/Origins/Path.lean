import Voronoi.Origins.Range

/-!
# Splitting the distant part of a path group
-/

namespace Voronoi.Origins

open Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition Heavy
variable [PartialOrder γ]
open Exponent.Nearest
variable {X : Type} [PseudoMetricSpace X]
variable {x : ι → X} {o : X} {S : ℝ} {Y W A B T : ι → ℝ}
variable {c : γ → X} {len : γ → ℝ}
variable {o₀ : γ}

variable (l : Layout I p t len c x Y A B)
include l

theorem in_node (mi : i ∈ I) (a : p i ≤ o₀) :
    dist (x i) (c o₀) ≤ 4*len (p i) := by
  linarith only [dist_triangle (x i) (c (p i)) (c o₀),l.placed i mi _ le_rfl,l.nested a]

theorem near_branch (o : X) (far : ∀ i ∈ I, 100*len (p i) < dist (x i) o)
    (know : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → k i = k j →
      ∃ v, p i ≤ v ∧ p j ≤ v) (e : ι → α × α) : Parts I e k (row x o) 2 := by
  apply parts o far (fun i m => (l.pos _ m).trans_le (l.coarse _ m))
  intro J j u i m y n
  obtain ⟨v,a,b⟩ := know (j m) (j n) (u i m y n).2
  exact (dist_triangle_right (x i) (x y) (c v)).trans
    (add_le_add (in_node l (j m) a) (in_node l (j n) b))

theorem far_count (w : Travel I a Y T N)
    (u : Angular I a (fun i => (r i,s i,k i)) p x A B T m)
    (v : ∀ i ∈ I, t i ≤ r i ∧ r i ≤ p i ∧ p i ≤ s i)
    (bottom : ∀ i ∈ I, r i ≤ o₀) (far : ∀ i ∈ I, 100*len (p i) < dist (x i) (c o₀)) :
    I.card ≤ price I a (fun i => (r i,s i,k i)) p * (2*(N+m)) := by
  have long (z) : Parts I (a.long z) p (row x (c o₀)) 2 :=
    near_branch l _ far (fun _ _ _ _ eq => ⟨_,eq.le,le_rfl⟩) _
  apply distribute (near_branch l _ far ?_ _) long
  · intro j _
    let J := cl I (row x (c o₀)) j
    have y : J ⊆ I := cl_sub ..
    let S := (2:ℝ)^j
    apply range (S:=S) (o:=c o₀) (fun _ z => w _ (z.trans y)) (u.sub y)
    intro i b
    have m := y b
    have eq : Dyadic.idx (dist (x i) (c o₀)) = j := (mem_cl.mp b).2
    have pos := (l.pos _ m).trans_le (l.coarse _ m)
    have h : 0 < dist (x i) (c o₀) := by linarith only [far _ m,pos]
    have low : S ≤ dist (x i) (c o₀) := by
      change (2:ℝ)^j ≤ _
      rw [←eq]; exact Dyadic.lower h
    have high : dist (x i) (c o₀) ≤ 2*S := by
      change _ ≤ 2*(2:ℝ)^j
      rw [←eq]; exact (Dyadic.band h rfl).2
    refine ⟨high,by linarith only [high,far _ m,l.coarse _ m,pos],?_⟩
    have a₀ := v i m
    linarith only [low,dist_triangle (x i) (c (r i)) (c o₀),l.placed _ m _ a₀.2.1,
      l.nested (bottom _ m),l.antitone a₀.1,l.room m m rfl]
  intro i y j z eq
  have h : s i = s j := (Prod.mk.inj (Prod.mk.inj eq).2).1
  exact ⟨s j,(v i y).2.2.trans_eq h,(v j z).2.2⟩

end
end Voronoi.Origins
