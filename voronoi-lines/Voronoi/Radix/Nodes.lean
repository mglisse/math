import Voronoi.Radix.Menu

/-!
# Choosing from two lists at a single cell
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}
open Heavy
variable {γ ι : Type} [Fintype γ] [PartialOrder γ]
variable {p a w u v s : γ} {A : Finset γ} {τ : Forest γ}

def offers (τ : Forest γ) (h : ℕ) (a p : γ) : Finset (Bool × γ) :=
  insert (false, Light.bottom τ a)
    ((cuts h (depth a)).image fun k => (true, Light.chooseExit τ p k))

theorem offers_card (τ : Forest γ) (h : ℕ) (a p : γ) :
    (offers τ h a p).card ≤ 2 * levels h + 1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right
    (card_image_le.trans (cuts_card ..)) 1)

def Suitable (τ : Forest γ) (h : ℕ) (A : Finset γ) (w : γ) (L : Finset (Bool × γ)) :=
  ∀ a ∈ A, ∀ p, w ≤ p →
    ∃ z ∈ L, Light.Useful A w z ∧ z ∈ offers τ h a p

theorem single (τ : Forest γ) (up : ∀ a ∈ A, a ≤ w)
    (l : u ∈ A) (eq : ∀ a ∈ A, depth a = depth u) (h : ℕ) :
    Suitable τ h A w {(false, Light.bottom τ u)} := by
  have top (a) (m : a ∈ A) : τ.top a = τ.top u :=
    (τ (up _ m) (up _ l)).elim (fun z => τ.same z (eq a m))
      (fun z => (τ.same z (eq a m).symm).symm)
  intro a m p _
  refine ⟨_,mem_singleton_self _,fun t mt => (Light.end_exists τ u).choose_spec _ (top _ mt),?_⟩
  rw [← Light.same_bottom τ (top _ m)]
  exact mem_insert_self ..

/-- A boundary belongs to both lists. The two extremal ancestors
certify its position even if their own choices are different. -/
theorem crossing (τ : Forest γ) (up : ∀ a ∈ A, a ≤ w)
    (i : u ∈ A) (l : ∀ a ∈ A, depth u ≤ depth a)
    (jv : v ∈ A) (g : ∀ a ∈ A, depth a ≤ depth v)
    (z : j < levels h) (e : piece h j (depth u) < piece h j (depth v)) :
    Suitable τ h A w ((boundaries h j (depth u) (depth v)).image
      fun t => (true,Light.chooseExit τ w t)) := by
  intro a m p wp
  obtain ⟨t,c,d⟩ := shared z e (l _ m) (g _ m)
  obtain ⟨b,y⟩ := between c
  obtain ⟨s,r⟩ := Light.exit_exists τ y
  have f : u ≤ s := (τ (up _ i) (r.1.trans (up _ jv))).resolve_right fun q =>
    r.2.1.not_ge ((depth_mono q).trans b)
  refine ⟨(true,s),?_,⟨r.1.trans (up _ jv),⟨_,i,f⟩,⟨_,jv,r.1⟩⟩,?_⟩
  · exact mem_image.mpr ⟨_,c,Prod.ext rfl (Light.same_exit (r.below (up _ jv) τ) τ)⟩
  exact mem_insert_of_mem (mem_image.mpr
    ⟨_,d,Prod.ext rfl (Light.same_exit (r.below ((up _ jv).trans wp) τ) τ)⟩)

theorem menus (τ : Forest γ) (size : Fintype.card γ ≤ 2^(h+2))
    (n : A.Nonempty) (up : ∀ a ∈ A, a ≤ w) :
    ∃ L, L.card ≤ base h ∧ Suitable τ h A w L := by
  obtain ⟨u,i,l⟩ := exists_min_image A depth n
  obtain ⟨v,j,g⟩ := exists_max_image A depth n
  rcases (l _ j).eq_or_lt with e|e
  · refine ⟨_,?_,single τ up i (fun a m =>
      le_antisymm ((g _ m).trans_eq e.symm) (l _ m)) h⟩
    rw [card_singleton]
    exact base_pos h
  obtain ⟨k,b,r,x⟩ := same_block e (depth_high size v)
  exact ⟨_,card_image_le.trans (boundaries_card x),crossing τ up i l j g b r⟩

end
end Voronoi.Radix
