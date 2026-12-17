import Proofs.Upper.LogInventory.Encode
import Proofs.Upper.LogInventory.Execute

namespace VASS.Ordinary.Raw.Logarithmic

open Rounding Chain
variable {d k b U R K L N M B m : ℕ} {G T W w u v : List (Arc d)}
    {x y z a c : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {J : Journey d} {A E : End d} {P : Sheet d}

open Reversible Journey

def cost (k b U : ℕ) :=
  let B := k+Raw.norm (clipped b)+1
  B+size B (scale k) b U

theorem realize (s : Schedule J k b) {n : Fin s.count → ℕ}
    (hk : 0 < k) (hd : d ≤ k) (he : Dyadic.reserve (scale k) (4*U) ≤ depthFactor b)
    (hn : Balance s.cycles s.path J.start J.finish n)
    (hc : Eligible J.graph J.start.stock J.finish.stock i s.cycles n (scale k) b U R) :
    ∃ H : Model d, H.Realizes J (cost k b U) R := by
  let B := k+Raw.norm (clipped b)+1
  have h₁ : 0 < B := Nat.succ_pos _
  have h₂ : d ≤ B := by unfold B;omega
  have h₃ : s.data.Size B := s.valid (by unfold B;omega)
  have h₄ : single s.cycles ≤ scale k := s.single.trans (Nat.le_add_right ..)
  obtain ⟨H,hH,hs⟩ := encoding s.data J.graph J.start.stock J.finish.stock i s.cycles n
    B (scale k) b U R h₁ h₂ h₃ h₄ (s.holds hn) hc
  refine ⟨H,hH,?_⟩
  intro v hv hb
  obtain ⟨r,hr,hr₁,hr₂⟩ := hs v hv hb
  let a := H.input v
  let e := H.output v
  have hl := s.length.trans s.bound
  have hv' : BoundUpdates J.graph b := fun _ h i => (s.updates _ h i).trans s.bound
  have hf := s.forward.relax s.entry hl hv' s.silent (a := a)
    (cut (fun i => (hr i).1))
  have hg := s.reverse.relax s.exit (by rw [back_length];exact hl) (Travel.reverse_update hv')
    (fun i hi => (s.silent i hi).reverse) (a := e) (cut (fun i => (hr i).2.1))
  have ha := marked s.left (a := a) (fun i => (hr i).1)
  have hh := marked s.right (a := e) (fun i => (hr i).2.1)
  have h : Balance s.cycles s.path (atStock J.start a) (atStock J.finish e) r := by
    intro i
    rw [← read_values]
    exact (hr i).2.2
  exact inventory J.graph (atStock J.start a) (atStock J.finish e) s.sites i s.start s.finish s.cycles s.tour s.path r k b U R
    hk s.bound s.length s.updates s.catalogue s.single s.tour_walk s.tour_size s.walk
    s.path_size s.entry s.exit hf hg ha hh he h hr₁ hr₂

end VASS.Ordinary.Raw.Logarithmic
