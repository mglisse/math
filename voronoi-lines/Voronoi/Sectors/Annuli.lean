import Voronoi.Sectors.Margins

/-!
# A single common frame for a small test
-/

namespace Voronoi.Sectors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Polar Facing
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {f : Frame R3}

open Ribbon (Edges Rows)
variable {m₀ L₀ D₀ : ℕ} {p : Parameters R3 q} {l₁ l₂ : ℝ}

open Breadth.Steps

theorem bundle (p : Parameters R3 q) (g : WideGap c (4*p.G) K) (high : 200*c ≤ p.δ)
    (pack : Spatial.Packing ℝ K D₀)
    {d₀ : Steps S c ε η J s w F (n*2+1)} (v : Directional d₀ V)
    (size : amount D₀ (2*m₀+1) ≤ n) (e₀ : Edges S F) :
    Nonempty (Bundle p c d₀.row (m₀+1)) := by
  obtain ⟨o,_,d,_,_,⟨b,_,h⟩,out⟩ :=
    (d₀.down e₀).select (k:=2*m₀+1) (by linarith only [g.two] : 0 < K) pack
      (by rw [card_univ,Fintype.card_fin]; exact size)
  choose r _ t using out
  obtain ⟨a,u,side⟩ := repeated (m:=m₀) (fun i => decide (r i ≤ b))
    (by rw [Fintype.card_bool]; exact Nat.lt_succ_self _)
  have pick := d₀.pin (pair b 1) e₀
  obtain ⟨f,axis,dir,sgn⟩ := Facing.axes pick.hit.mem pick.mem (toward V a)
  let row : Rows S F (m₀+1) := fun i => d₀.row (pair (r (u i)) 0)
  have bounds (i) (e : Edges S F) : Witness S f.N (p.δ/2) (row i e) e.val.1 e.val.2 ∧
      d.lo (u i) ≤ 20*β S f.N (row i e) ∧ c*β S f.N (row i e) ≤ 8*d.hi (u i) := by
    rw [axis]
    exact d₀.witness g (by linarith only [high]) e₀ h d.core_pos (d.near (u i)) (t (u i)) e
  obtain ⟨seq,within⟩ := margins g d₀.setup.pos d (J:=row) e₀ bounds
  refine ⟨f,_,_,fun i => pair (r (u i)) 0,seq,fun i e =>
    ⟨(bounds i e).1,within i e,?_⟩,?_⟩
  · exact v.read g (by linarith only [high,d₀.setup.pos]) e₀ h d.core_pos (d.near (u i))
      (t (u i)) axis dir (by rw [side i]; exact sgn) e
  intro i hi x hx
  rw [dir]
  exact d₀.dir _ hi _ hx _ pick.hit.mem _ pick.mem

end
end Voronoi.Sectors
