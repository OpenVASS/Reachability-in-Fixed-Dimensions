import Proofs.Upper.Planar.Cuts

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : Arc d}

theorem Floors.next (h : Floors G x) (hw : Run G x w y) : Floors G y :=
  fun i hi => (h i hi).next hw

def ShallowRule (G : List (Arc d)) (B M : ℕ) :=
  ∀ {x y w}, Run G x w y → ReachControl G y.pc x.pc → Shallow G B x w → Flat G x y M

def DeepRule (G : List (Arc d)) (B : ℕ) :=
  ∀ {x y w}, Run G x w y → x.pc = y.pc → Floors G x →
    Deep G B x → Deep G B y → Flat G x y B

theorem Eligible.tail {s : Finset ℕ} (hs : Eligible G B x (u ++ v) s)
    (hu : Run G x u y) : Eligible G B y v s := by
  rintro a b z rfl hn ha
  exact hs (u ++ a) b z (List.append_assoc ..).symm hn (hu.append ha)

theorem cover {s : Finset ℕ} (hs : ShallowRule G B M) (hd : DeepRule G B)
    (hw : Run G x w y) (hr : ReachControl G y.pc x.pc) (hf : Floors G x)
    (he : Eligible G B x w s) :
    Flat G x y ((s.card+1)*(M+B+2)) := by
  induction s using Finset.strongInductionOn generalizing x w with
  | _ s ih =>
    rcases first_deep G x w B with h|⟨u,v,z,rfl,hn,hu,hu',hz⟩
    · exact (hs hw hr h).weaken (by rw [Nat.succ_mul];omega)
    have hv := hw.cut_unique hu
    have hi := he _ _ z rfl hn hu hz
    have h₁ := hs hu (ReachControl.trans ⟨_,hv.walk⟩ hr) hu'
    obtain ⟨c,a,r,t,l,hc,ht,hp,ha,hh,hv',he'⟩ := last_at hv hn hz (he.tail hu)
    have h₂ := hd hc hp (hf.next hu) hz ht
    have hl := (hu.append hc).append (Run.single ha hh)
    have h₃ := ih _ (Finset.erase_ssubset hi) hv' (hr.trans ⟨_,hl.walk⟩) (hf.next hl) he'
    apply (((h₁.append h₂).append (Flat.edge ha hh)).append h₃).weaken
    have hpos := Finset.card_pos.mpr ⟨_,hi⟩
    have hk : (s.erase z.pc).card+1 = s.card := by rw [Finset.card_erase_of_mem hi];omega
    rw [hk,Nat.succ_mul,add_comm]

theorem cover_all (hs : ShallowRule G B M) (hd : DeepRule G B)
    (hw : Run G x w y) (hr : ReachControl G y.pc x.pc) (hf : Floors G x)
    (hl : G.length ≤ L) :
    Flat G x y ((L+1)*(M+B+2)) := by
  have he : Eligible G B x w (G.map Arc.src).toFinset := by
    rintro u v z rfl hn hu _
    exact start_address (hw.cut_unique hu) hn
  have hc : (G.map Arc.src).toFinset.card ≤ G.length := by
    simpa using List.toFinset_card_le (G.map Arc.src)
  exact (cover hs hd hw hr hf he).weaken (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hc.trans hl)))

end VASS.Ordinary.Raw.Plane
