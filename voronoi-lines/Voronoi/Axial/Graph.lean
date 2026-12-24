import Voronoi.Axial.Statistic

/-!
# A graph of pair witnesses in angular intervals
-/

namespace Voronoi.Axial

open Exponent AngularCount
open scoped Classical
noncomputable section

open Set
variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L : ι → Site R3}
variable {O P Q u v w X Y : R3}
variable {x y s t r R D H J K M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n m : ℕ} {l₀ z₀ : Fin n → ℝ}

/-- The four-line form leaves the other sites unrestricted. -/
def meeting (L : ι → Site R3) (f : Frame R3) (δ x y : ℝ) (a b c d : ι) :=
  ∃ P : Observation, Match (({a,b,c,d} : Finset ι).image L) f (L a) (L b) (L c) (L d) δ x y P

/-- Only the labels on a path of three edges need to be tested
together. The two outside edges can use unrelated points. -/
structure Graph (V : Finset ι) (G : ι → ι → Prop) (L : ι → Site R3) (f : Frame R3)
    (l₀ z₀ : Fin n → ℝ) (δ : ℝ) : Prop where
  loop : ∀ i, ¬ G i i
  symm : ∀ ⦃i j⦄, G i j → G j i
  dir : ∀ ⦃i j⦄, i ∈ V → j ∈ V → i ≠ j → (L i).u ≠ (L j).u
  cap : ∀ i ∈ V, ‖(L i).u-f.e‖ ≤ δ
  tilt : ∀ k, ∀ i ∈ V, |inner ℝ (L i).u f.N| ≤ δ*(4*l₀ k)
  test : ∀ ⦃a b c d⦄, a ∈ V → b ∈ V → c ∈ V → d ∈ V →
    G a b → G c b → G c d → a ≠ c → b ≠ d → a ≠ d →
      ∀ k, meeting L f δ (l₀ k) (z₀ k) a b c d

namespace Graph
variable {G : ι → ι → Prop} (H₀ : Graph V G L f l₀ z₀ δ)
include H₀

theorem sub (t : Fin m ↪o Fin n) : Graph V G L f (l₀ ∘ t) (z₀ ∘ t) δ :=
  ⟨H₀.loop,H₀.symm,H₀.dir,H₀.cap,fun _ => H₀.tilt _,
    fun _ _ _ _ ma mb mc md ab cb cd ac bd ad _ => H₀.test ma mb mc md ab cb cd ac bd ad _⟩

theorem exclude (T : Settings F δ) (I : Windows F l₀ z₀) (many : F.count ≤ n)
    (ma : a ∈ V) (mb : b ∈ V) (mc : c ∈ V) (md : d ∈ V)
    (ab : G a b) (cb : G c b) (cd : G c d) (ac : a ≠ c) (bd : b ≠ d)
    (le : ∀ k, stat f L l₀ k a ≤ stat f L l₀ k c ∧
      stat f L l₀ k c ≤ stat f L l₀ k b ∧ stat f L l₀ k b ≤ stat f L l₀ k d) : False := by
  have diff {i j} (e : G i j) : i ≠ j := by rintro rfl; exact H₀.loop i e
  have ad : a ≠ d := by
    rintro rfl
    apply I.separates T many (H₀.dir mc mb (diff cb)) (H₀.cap _ mc) (H₀.cap _ mb)
      (fun _ => H₀.tilt _ _ mc) (fun _ => H₀.tilt _ _ mb)
    intro k
    exact (le k).2.1.antisymm ((le k).2.2.trans (le k).1)
  let W := ({a,b,c,d} : Finset ι).image L
  have inc : W ⊆ V.image L := by
    apply Finset.image_mono
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ma
    · exact mb
    · exact mc
    · exact md
  refine alternation (W:=W) (f:=f) T I many
    (Finset.mem_image_of_mem L (by simp)) (Finset.mem_image_of_mem L (by simp))
    (Finset.mem_image_of_mem L (by simp)) (Finset.mem_image_of_mem L (by simp))
    (H₀.dir ma mb (diff ab)) (H₀.dir ma mc ac) (H₀.dir mc mb (diff cb)) (H₀.dir mb md bd)
    (H₀.dir mc md (diff cd)) ?_ ?_ le (H₀.test ma mb mc md ab cb cd ac bd ad) ?_
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (inc hi)
    exact H₀.cap _ hx
  · intro k i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (inc hi)
    exact H₀.tilt _ _ hx
  · intro k
    obtain ⟨P,z⟩ := H₀.test md mc mb ma (H₀.symm cd) (H₀.symm cb) (H₀.symm ab)
      bd.symm ac.symm ad.symm k
    have e : ({d,c,b,a} : Finset ι).image L = W := by
      unfold W
      congr 1
      ext
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [e] at z
    exact ⟨P,z.ray,z.start,z.stop,z.tie.symm,z.ld.trans_eq z.tie.symm,
      z.lc.trans_eq z.tie.symm,z.near⟩

end Graph

end
end Voronoi.Axial
