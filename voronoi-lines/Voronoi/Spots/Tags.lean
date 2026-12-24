import Voronoi.Spots.Small

/-!
# The bit that puts the selected children together
-/

namespace Voronoi.Spots

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors Orders.Space
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {S : Finset E} {f : Grid S}
variable {x y z : E} {v u t k s D a : ℕ} {K R ε : ℝ} {w : E → ℕ}
variable {b : ℕ → E → Bool} {V : ι → Finset E} {T U : Finset ι}


variable {W : Finset E} {n : ℕ}

def Chosen (f : Grid S) (k s n : ℕ) (W : Finset E) :=
  ∃ (u : ℕ) (z : E),
    f.scale (layer k s (u+1)) ≤ 128 * width W ∧
    (∀ x ∈ W, f.point (layer k s (u+1)) x = z) ∧
    encode (options f k s u z) (fine f k s u W) = n

theorem at_level (mk : 0 < k) (p : Packing E (2*16^k+2) D)
    (pad : f.Padded W (width W))
    (m : W ⊆ S) (d : 0 < width W) (full : W.Nonempty) :
    ∃ s < k, ∃ n < 2^(D*2), Chosen f k s n W := by
  obtain ⟨x,hx⟩ := full
  obtain ⟨t,a,j,c⟩ := padded pad d
  let s := (t-1)%k
  let u := (t-1)/k
  have sm : s < k := Nat.mod_lt _ mk
  have ht : layer k s (u+1) = t := by
    have e := Nat.mod_add_div (t-1) k
    unfold s u
    rw [layer,mul_comm _ k]
    omega
  let z := f.point t x
  have g : ∀ y ∈ W, f.point (layer k s (u+1)) y = z :=
    fun y hy => ht.symm ▸ c _ hy _ hx
  have w := fine_mem (u:=u) (s:=s) (k:=k) m g
  exact ⟨s,sm,_,(encode_lt w).trans_le (options_bound sm p),u,z,ht.symm ▸ j,g,rfl⟩

def flags (f : Grid S) (k s n u : ℕ) (x : E) : Prop :=
  ∃ y ∈ S, f.point (layer k s u) y = x ∧
    ∃ A ∈ options f k s u (f.point (layer k s (u+1)) y), encode
      (options f k s u (f.point (layer k s (u+1)) y)) A = n ∧ x ∈ A

def marked (f : Grid S) (k s n u : ℕ) (x : E) : Bool :=
  decide (flags f k s n u x)

theorem odd (f : Grid S) (b : ℕ → E → Bool) (x : E) :
    tag f k s b (2*u+1) x =
      (f.point (layer k s (u+1)) x,b u (f.point (layer k s u) x)) := by
  rw [tag,show (2*u+1+1)/2 = u+1 by omega,show (2*u+1)%2 = 1 by omega,
    show (2*u+1)/2 = u by omega,if_neg (by decide : (1:ℕ) ≠ 0)]

def group (f : Grid S) (k s n : ℕ) := tag f k s (marked f k s n)

theorem selected (sm : s < k) (sub : W ⊆ S) (large : 512 ≤ 16^k * ε) (a : Chosen f k s n W) :
    ∃ t z, (∀ x ∈ W, group f k s n t x = z) ∧
      ∀ x ∈ S, group f k s n t x = z → ∃ y ∈ W, dist x y ≤ ε * width W := by
  obtain ⟨u,z,l,d,h⟩ := a
  let A := fine f k s u W
  have mem : A ∈ options f k s u z := fine_mem sub d
  refine ⟨2*u+1,(z,true),?_,?_⟩
  · intro x hx
    rw [group,odd,d _ hx,Prod.mk.injEq]
    refine ⟨rfl,?_⟩
    rw [marked,decide_eq_true_eq,flags]
    refine ⟨x,sub hx,rfl,A,?_,?_,mem_image_of_mem _ hx⟩
    · rwa [d _ hx]
    rwa [d _ hx]
  intro x hx eq
  rw [group,odd,Prod.mk.injEq] at eq
  obtain ⟨p,q⟩ := eq
  rw [marked,decide_eq_true_eq,flags] at q
  obtain ⟨y,_,e,B,m,c,r⟩ := q
  have v := (f.coarser (layer_step sm u).1 e).trans p
  rw [v] at c m
  rw [encode_inj m mem (c.trans h.symm)] at r
  exact close hx sub large l r

end
end Voronoi.Spots
