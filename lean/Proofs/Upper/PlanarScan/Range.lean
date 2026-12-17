import Statements.PlanarScan
import Proofs.Upper.LicensedStops.Theorem
import Proofs.Upper.PlanarPart.Theorem
import Proofs.Upper.SelectedSide.Mixed

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d l p q r L M V₀ h s U B E D S N X K z a b : ℕ} {G w u v : List (Arc d)}
    {x y : Config d} {J W V : Finset (Fin d)} {A : Chunk d} {H : Space d}
    {t : List (Site d)} {Z : MovementPlan d} {m : List (MovementPlan d)}
    {cs : List (Chunk d)} {R C : ℕ → ℕ}

namespace Scales

def Shrinks (P : ℕ → ℕ → Prop) :=
  ∀ {x y x' y'}, x ≤ x' → y' ≤ y → P x y → P x' y'

/-- A request works on any remaining subinterval and returns a
smaller one, spending at most K steps in the exponent. -/
def Request (d p q K : ℕ) (P : ℕ → ℕ → Prop) :=
  ∀ a b z, p ≤ a → b ≤ q → a + Scan.width d (K + z) ≤ b →
    ∃ x y, WindowLeft d a b z x y ∧ P x y

variable {P Q : ℕ → ℕ → Prop}

theorem fixed (hp : P p q) (hs : Shrinks P) : Request d p q K P := by
  intro a b z ha hb h
  exact ⟨a,b,⟨le_rfl,le_rfl,(Nat.add_le_add_left
    (Scan.width_mono d (Nat.le_add_left ..)) _).trans h⟩,hs ha hb hp⟩

theorem Request.map (h : Request d p q K P) (hk : K ≤ N)
    (hp : ∀ x y, P x y → Q x y) : Request d p q N Q := by
  intro a b z ha hb h'
  obtain ⟨x,y,hxy,hp'⟩ := h a b z ha hb
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hk z)) _).trans h')
  exact ⟨x,y,hxy,hp x y hp'⟩

theorem Request.pair (h : Request d p q K P) (g : Request d p q N Q)
    (hs : Shrinks P) : Request d p q (K+N) (fun x y => P x y ∧ Q x y) := by
  intro a b z ha hb h'
  rw [Nat.add_assoc] at h'
  obtain ⟨x,y,⟨hl,hr,hw⟩,hp⟩ := h a b (N+z) ha hb h'
  obtain ⟨u,v,⟨hi,hj,hv⟩,hq⟩ := g x y z (ha.trans hl) (hr.trans hb) hw
  exact ⟨u,v,⟨hl.trans hi,hj.trans hr,hv⟩,hs hi hj hp,hq⟩

theorem series {I : Type} (c : List I) (f : I → ℕ → ℕ → Prop)
    (hs : ∀ i ∈ c, Shrinks (f i)) (h : ∀ i ∈ c, Request d p q K (f i)) :
    Request d p q (c.length*K) (fun x y => ∀ i ∈ c, f i x y) := by
  induction c with
  | nil =>
    intro a b z ha hb hw
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add] at hw
    exact ⟨a,b,⟨le_rfl,le_rfl,hw⟩,by simp⟩
  | cons i c ih =>
    have hi := ih (fun _ he => hs _ (List.mem_cons_of_mem _ he))
      (fun _ he => h _ (List.mem_cons_of_mem _ he))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply ((h i List.mem_cons_self).pair hi (hs i List.mem_cons_self)).map le_rfl
    intro x y he j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact he.1
    exact he.2 _ hj

end Scales
end VASS.Ordinary.Raw.Terminal
