import Proofs.Upper.ThinStore.Trace

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


namespace Subpiece

def dataSize (L : ℕ) := L+L*L+1

theorem store (h : Subpiece F x w y) (ht : Thin F.graph J x w U)
    (hf : Used F L) (he : cycleSpace F.graph ≤ H) (hj : Responsive J H)
    (hs : frameSize d (dataSize L) U ≤ M) :
    ∃ s, Child F H L M s ∧ s.Represents F.graph x y := by
  rcases ht with rfl|⟨i,hi,hl⟩
  · have hr := h.run
    cases hr
    exact ⟨Chain.bridge x.stock x.stock,rfl,idle _ _⟩
  have hh : L ≤ dataSize L := by unfold dataSize;omega
  obtain ⟨Z,hz,hk⟩ := frame_store (support x w y) (Eliminate.unit i) (dataSize L) U
    ((h.used hf).enlarge hh) (h.box hl)
  have hx : dataSize L * Store.width U ≤ M :=
    le_trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) hs
  have ha := hj i hi
  refine ⟨visit Z,⟨_,wall_le,ha.dimension_eq,hz.used.enlarge hx,
    hz.space H ((cycleSpace_mono h.sub).trans he),?_⟩,h.represents hz⟩
  intro hg
  exact (hk H ((h.framed hg).enlarge (Nat.le_succ _)) ha
    (fun j => Visits.unit_fit i j (Nat.succ_pos _))).enlarge hs

theorem budget : ∃ a, ∀ d L U, d ≤ L →
    frameSize d (dataSize L) U ≤ elementary a (L+U) := by
  let x (p : Framed.Data) := p.L+p.B
  have h := elementary_start x
  have hl : Bounds.Within (elementaryFamily x) Framed.Data.L := h.lower fun _ => Nat.le_add_right ..
  have hb : Bounds.Within (elementaryFamily x) Framed.Data.B := h.lower fun _ => Nat.le_add_left ..
  have hd : Bounds.Within (elementaryFamily x) Framed.Data.d := hl.lower Framed.Data.h
  obtain ⟨a,ha⟩ := Framed.frame_bound hd ((hl.add (hl.mul hl)).add (.const 1)) hb
  exact ⟨a,fun d L U he => ha ⟨d,L,U,he⟩⟩

end Subpiece

theorem thin_store : ThinStore := by
  obtain ⟨a,ha⟩ := Subpiece.budget
  refine ⟨a,?_⟩
  intro d F J H L U hd hf he hj M
  have hh {x w y} (h : Subpiece F x w y) (ht : Thin F.graph J x w U) :=
    h.store ht hf he hj (ha d L U hd)
  refine ⟨fun _ _ _ => hh,?_⟩
  rintro ⟨u,v,z,hw,hu,hv,hl,hr⟩
  have h₁ : Subpiece F F.start u z := ⟨[],v,hw,.nil _,hu,hv⟩
  have h₂ : Subpiece F z v F.finish :=
    ⟨u,[],hw.trans (List.append_nil _).symm,hu,hv,.nil _⟩
  obtain ⟨s,hs,hs'⟩ := hh h₁ hl
  obtain ⟨t,ht,ht'⟩ := hh h₂ hr
  exact ⟨s,t,hs,ht,hs'.last.trans ht'.first.symm,Chain.bind hs' ht'⟩

end VASS.Ordinary.Raw.Terminal
